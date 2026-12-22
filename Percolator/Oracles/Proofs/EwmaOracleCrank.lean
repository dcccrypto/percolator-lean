import Percolator.Oracles.Audit.EwmaOracle
import Percolator.Oracles.Proofs.OraclesCpiHelper

/-!
# Percolator.Oracles.Proofs.EwmaOracleCrank

Kernel-pure proofs of `EwmaOracle` Promises 3, 4, and 7 directly over REAL
`Percolator.EwmaOracle.dispatch`:
- `ewmaUnknownOpRejects_proved`: empty ix or `op ≥ 3` rejects pre-CPI.
- `ewmaCrankGuardAndBounds_proved`: Op 1 pre-CPI guard & pinning + pure
  `computeSettleStepU64` monotonicity/step-cap + `clampAfterHoursBandU64` band bounds.
- `ewmaCrankRejectsTerminatedOrSpoofed_proved`: Op 1 rejects pre-CPI (`cpiTrace = []`)
  whenever `state ∉ {STATE_LIVE, STATE_SETTLING}` or `percProg`/`mkt` is spoofed.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

theorem ewo_exec_err_accts {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {e : UInt64} {t : SvmState}
    (hErr : Percolator.EwmaOracle.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t) :
    ewmaOk c pid ms sg ix = false ∧ (runEwma c pid ms sg ix).accts = c.accts := by
  simp [ewmaOk, runEwma, Contract.succeeded, executeChainTxn, hErr]

private theorem ewo_withCpi_readU8 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    ({ s with cpiHandler := h }).readU8 p = s.readU8 p := rfl

private theorem ewo_withCpi_readU32 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    ({ s with cpiHandler := h }).readU32 p = s.readU32 p := rfl

private theorem ewo_withCpi_readU64 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    ({ s with cpiHandler := h }).readU64 p = s.readU64 p := rfl

private theorem ewo_withCpi_readPubkey (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    readPubkey { s with cpiHandler := h } p = readPubkey s p := rfl

theorem ewo_dispatch_with_eq_op {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpiH : VerifyCpiHandler}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) :
    let s0 := { serializeTx c ms sg ix pid with cpiHandler := cpiH }
    Percolator.EwmaOracle.dispatch ACC_MEM_LO s0 =
      if byteArrayRead ix 0 == 0 then Percolator.EwmaOracle.handleInitEwmaOracle ACC_MEM_LO s0
      else if byteArrayRead ix 0 == 1 then Percolator.EwmaOracle.handleCrank ACC_MEM_LO s0
      else if byteArrayRead ix 0 == 2 then Percolator.EwmaOracle.handleTriggerSettle ACC_MEM_LO s0
      else SolanaM.fail PErr.invalidInstruction s0 := by
  intro s0
  have hv := hB.valid_input_withCpi pid cpiH
  have hParse : Input.parseIxOnly ACC_MEM_LO s0 =
      SvmStep.ok (UInt64.ofNat (txAccSpecs c ms sg).length, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0,
        ({ ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8,
           len := UInt64.ofNat ix.size } : LeanSVM.ByteSlice),
        afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) s0 :=
    hv.parseIxOnly_valid
  have hGe1 : (decide ((1 : UInt64) ≤ UInt64.ofNat ix.size)) = true := by
    simp only [decide_eq_true_eq]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.2.2
                                                    omega)]
      exact hPos)
  have hOp0 : s0.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
    simpa [s0] using ix_readU8 (pid := pid) hB (off := 0) hPos
  unfold Percolator.EwmaOracle.dispatch
  simp only [Bind.bind, SolanaM.bind, hParse, SolanaM.require, ge_iff_le, hGe1, ↓reduceIte,
    SolanaM.pure, loadU8, rawLoadU8, SvmState.readU8, hOp0]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

/-- **Promise 7 (`EwmaUnknownOpRejects`).** -/
theorem ewmaUnknownOpRejects_proved : EwmaUnknownOpRejects := by
  intro c pid ms sg ix cpiH hB hBad
  have hForCpi : ∀ hC : VerifyCpiHandler,
      ∃ e t, ewmaDispatchWith c pid ms sg ix hC = .err e t ∧ t.cpiTrace = [] := by
    intro hC
    have hv := hB.valid_input_withCpi pid hC
    have hParse : Input.parseIxOnly ACC_MEM_LO
        { serializeTx c ms sg ix pid with cpiHandler := hC } =
        SvmStep.ok (UInt64.ofNat (txAccSpecs c ms sg).length, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0,
          ({ ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8,
             len := UInt64.ofNat ix.size } : LeanSVM.ByteSlice),
          afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
          { serializeTx c ms sg ix pid with cpiHandler := hC } := hv.parseIxOnly_valid
    rcases hBad with hZero | hGe3
    · refine ⟨Err.invalidInstructionData,
        { serializeTx c ms sg ix pid with cpiHandler := hC }, ?_, rfl⟩
      unfold ewmaDispatchWith Percolator.EwmaOracle.dispatch
      have h0 : (decide ((1 : UInt64) ≤ UInt64.ofNat ix.size)) = false := by
        rw [hZero]
        decide
      simp only [Bind.bind, SolanaM.bind, hParse, SolanaM.require, ge_iff_le, h0,
        Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
    · have hPos : 0 < ix.size := by
        cases hSz : ix.size with
        | zero =>
          have hB0 : byteArrayRead ix 0 = 0 := by
            unfold byteArrayRead
            simp [hSz]
          rw [hB0] at hGe3
          exact absurd hGe3 (by decide)
        | succ _ => exact Nat.succ_pos _
      have hDisp := ewo_dispatch_with_eq_op (pid := pid) (cpiH := hC) hB hPos
      have hNe0 : (byteArrayRead ix 0 == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        rw [h] at hGe3
        exact absurd hGe3 (by decide)
      have hNe1 : (byteArrayRead ix 0 == 1) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        rw [h] at hGe3
        exact absurd hGe3 (by decide)
      have hNe2 : (byteArrayRead ix 0 == 2) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        rw [h] at hGe3
        exact absurd hGe3 (by decide)
      refine ⟨PErr.invalidInstruction,
        { serializeTx c ms sg ix pid with cpiHandler := hC }, ?_, rfl⟩
      unfold ewmaDispatchWith
      rw [hDisp]
      dsimp only
      rw [hNe0, hNe1, hNe2]
      rfl
  obtain ⟨e, t, hErr, hTr⟩ := hForCpi cpiH
  obtain ⟨eD, tD, hErrD, _⟩ := hForCpi defaultCpiHandler
  have hDef : Percolator.EwmaOracle.dispatch ACC_MEM_LO
      (serializeTx c ms sg ix pid) = .err eD tD := by
    simpa [ewmaDispatchWith, serializeTx] using hErrD
  exact ⟨⟨e, t, hErr, hTr⟩, ewo_exec_err_accts hDef⟩

/-! ### Pure Bounds: `computeSettleStepU64` and `clampAfterHoursBandU64` -/

theorem computeSettleStepU64_bounds (cur target maxStep : UInt64) (isEmpty : Bool) :
    let nxt := computeSettleStepU64 cur target maxStep isEmpty
    (isEmpty = true → nxt = target) ∧
    (isEmpty = false →
      min cur.toNat target.toNat ≤ nxt.toNat ∧
      nxt.toNat ≤ max cur.toNat target.toNat ∧
      (if cur ≤ target then nxt.toNat - cur.toNat ≤ maxStep.toNat
       else cur.toNat - nxt.toNat ≤ maxStep.toNat)) := by
  dsimp only
  unfold computeSettleStepU64
  cases isEmpty with
  | true => exact ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩
  | false =>
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, ge_iff_le]
    by_cases hLe : cur ≤ target
    · simp only [hLe, ↓reduceIte]
      have hLeN : cur.toNat ≤ target.toNat := UInt64.le_iff_toNat_le.mp hLe
      have hD : (target - cur).toNat = target.toNat - cur.toNat :=
        UInt64.toNat_sub_of_le target cur hLe
      have hTLt : target.toNat < 2 ^ 64 := target.toNat_lt
      by_cases hLt : target - cur < maxStep
      · simp only [hLt, ↓reduceIte]
        have hLtN : (target - cur).toNat < maxStep.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        have hAdd : (cur + (target - cur)).toNat = target.toNat := by
          rw [UInt64.toNat_add, hD, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hAdd]
        omega
      · simp only [hLt, ↓reduceIte]
        have hGeN : maxStep.toNat ≤ (target - cur).toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hLt
          omega
        have hAdd : (cur + maxStep).toNat = cur.toNat + maxStep.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        rw [hAdd]
        omega
    · simp only [hLe, ↓reduceIte]
      have hGtN : target.toNat < cur.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hLe
        omega
      have hLeC : target ≤ cur := UInt64.le_iff_toNat_le.mpr (by omega)
      have hD : (cur - target).toNat = cur.toNat - target.toNat :=
        UInt64.toNat_sub_of_le cur target hLeC
      by_cases hLt : cur - target < maxStep
      · simp only [hLt, ↓reduceIte]
        have hLtN : (cur - target).toNat < maxStep.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        have hSub : (cur - (cur - target)).toNat = target.toNat := by
          rw [UInt64.toNat_sub_of_le cur (cur - target) (UInt64.le_iff_toNat_le.mpr (by omega)), hD]
          omega
        rw [hSub]
        omega
      · simp only [hLt, ↓reduceIte]
        have hGeN : maxStep.toNat ≤ (cur - target).toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hLt
          omega
        have hSub : (cur - maxStep).toNat = cur.toNat - maxStep.toNat :=
          UInt64.toNat_sub_of_le cur maxStep (UInt64.le_iff_toNat_le.mpr (by omega))
        rw [hSub]
        omega

theorem clampAfterHoursBandU64_bounds
    (cur cand lastLive bandDelta : UInt64) (ahBandBps : UInt16) (premUp : Bool)
    (hB : ahBandBps ≠ 0) (hL : lastLive ≠ 0) :
    let bandLo := if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN
    let bandHi := if lastLive ≤ MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE
    let res := clampAfterHoursBandU64 cur cand lastLive bandDelta ahBandBps premUp
    (premUp = true → (bandHi ≤ cur → res = cur) ∧ (cur < bandHi → res ≤ bandHi)) ∧
    (premUp = false → (cur ≤ bandLo → res = cur) ∧ (bandLo < cur → bandLo ≤ res)) := by
  dsimp only
  unfold clampAfterHoursBandU64
  have hOff : (ahBandBps == 0 || lastLive == 0) = false := by
    simp [beq_eq_false_iff_ne, hB, hL]
  simp only [hOff, Bool.false_eq_true, ↓reduceIte, ge_iff_le]
  cases premUp with
  | true =>
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    simp only [↓reduceIte]
    let bandHi := if lastLive ≤ MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE
    change (bandHi ≤ cur → (if bandHi ≤ cur then cur else if cand ≤ bandHi then cand else bandHi) = cur) ∧
      (cur < bandHi → (if bandHi ≤ cur then cur else if cand ≤ bandHi then cand else bandHi) ≤ bandHi)
    constructor
    · intro hGe
      simp [hGe]
    · intro hLt
      have hNotGe : ¬ bandHi ≤ cur :=
        fun h => absurd (UInt64.lt_of_lt_of_le hLt h) (UInt64.lt_irrefl _)
      simp only [hNotGe, ↓reduceIte]
      split
      · assumption
      · exact UInt64.le_refl _
  | false =>
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    let bandLo := if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN
    change (cur ≤ bandLo → (if cur ≤ bandLo then cur else if bandLo ≤ cand then cand else bandLo) = cur) ∧
      (bandLo < cur → bandLo ≤ (if cur ≤ bandLo then cur else if bandLo ≤ cand then cand else bandLo))
    constructor
    · intro hLe
      simp [hLe]
    · intro hGt
      have hNotLe : ¬ cur ≤ bandLo :=
        fun h => absurd (UInt64.lt_of_lt_of_le hGt h) (UInt64.lt_irrefl _)
      simp only [hNotLe, ↓reduceIte]
      split
      · assumption
      · exact UInt64.le_refl _

theorem clampAfterHoursBandU64_step_le
    (cur cand lastLive bandDelta maxStep : UInt64) (ahBandBps : UInt16) (premUp : Bool)
    (hCand : if premUp then cur ≤ cand ∧ cand.toNat - cur.toNat ≤ maxStep.toNat
             else cand ≤ cur ∧ cur.toNat - cand.toNat ≤ maxStep.toNat) :
    let res := clampAfterHoursBandU64 cur cand lastLive bandDelta ahBandBps premUp
    if cur ≤ res then res.toNat - cur.toNat ≤ maxStep.toNat
    else cur.toNat - res.toNat ≤ maxStep.toNat := by
  dsimp only
  unfold clampAfterHoursBandU64
  by_cases hOff : (ahBandBps == 0 || lastLive == 0) = true
  · simp only [hOff, ↓reduceIte]
    cases premUp with
    | true =>
      simp only [↓reduceIte] at hCand
      simp only [hCand.1, ↓reduceIte]
      exact hCand.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hCand
      have hLeN := UInt64.le_iff_toNat_le.mp hCand.1
      split
      · rename_i h
        have := UInt64.le_iff_toNat_le.mp h
        omega
      · exact hCand.2
  · have hOffF : (ahBandBps == 0 || lastLive == 0) = false := Bool.eq_false_iff.mpr hOff
    simp only [hOffF, Bool.false_eq_true, ↓reduceIte]
    cases premUp with
    | true =>
      simp only [↓reduceIte, ge_iff_le] at hCand ⊢
      have hLeN := UInt64.le_iff_toNat_le.mp hCand.1
      generalize (if lastLive ≤ MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE) = bHi
      by_cases hGe : bHi ≤ cur
      · simp only [hGe, ↓reduceIte, UInt64.le_refl]
        omega
      · simp only [hGe, ↓reduceIte]
        have hLtN : cur.toNat < bHi.toNat := by
          have := mt UInt64.le_iff_toNat_le.mpr hGe
          omega
        by_cases hC : cand ≤ bHi
        · simp only [hC, ↓reduceIte, hCand.1]
          exact hCand.2
        · simp only [hC, ↓reduceIte]
          have hGtN : bHi.toNat < cand.toNat := by
            have := mt UInt64.le_iff_toNat_le.mpr hC
            omega
          have hLeB : cur ≤ bHi := UInt64.le_iff_toNat_le.mpr (by omega)
          simp only [hLeB, ↓reduceIte]
          omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ge_iff_le] at hCand ⊢
      have hLeN := UInt64.le_iff_toNat_le.mp hCand.1
      generalize (if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN) = bLo
      by_cases hLe : cur ≤ bLo
      · simp only [hLe, ↓reduceIte, UInt64.le_refl]
        omega
      · simp only [hLe, ↓reduceIte]
        have hGtN : bLo.toNat < cur.toNat := by
          have := mt UInt64.le_iff_toNat_le.mpr hLe
          omega
        by_cases hC : bLo ≤ cand
        · simp only [hC, ↓reduceIte]
          split
          · rename_i h
            have := UInt64.le_iff_toNat_le.mp h
            omega
          · exact hCand.2
        · simp only [hC, ↓reduceIte]
          have hLtN : cand.toNat < bLo.toNat := by
            have := mt UInt64.le_iff_toNat_le.mpr hC
            omega
          split
          · rename_i h
            have := UInt64.le_iff_toNat_le.mp h
            omega
          · omega

private theorem ewo_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β)
    (g : β → SolanaM γ) : ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  cases h : m s with
  | ok a s1 => simp [Bind.bind, SolanaM.bind, h]
  | err e s1 => simp [Bind.bind, SolanaM.bind, h]

private theorem ewo_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) :
    (Pure.pure a >>= f) = f a := rfl

private theorem ewo_cpiFree_nextCursor (v : AccountView) : CpiFree (AccountView.nextCursor v) := by
  intro s
  constructor
  · intro a u h
    rw [((nextCursor_ok_iff v a s u).mp h).1]
  · intro e u h
    unfold AccountView.nextCursor at h
    simp only [Bind.bind, SolanaM.bind, rawLoadU8] at h
    split at h
    · cases h
    · cases h

private theorem ewo_cpiFree_skipAccounts (p : Ptr) (k : UInt64) :
    CpiFree (Input.skipAccounts p k) := by
  induction kNat : k.toNat generalizing p k with
  | zero =>
    have hk0 : k = 0 := UInt64.toNat_inj.mp (kNat.trans rfl)
    subst hk0
    intro s
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    constructor
    · intro _ _ h
      cases h
      rfl
    · intro _ _ h
      cases h
  | succ m ih =>
    have hkNe : k ≠ 0 := fun h => by
      subst h
      simp at kNat
    unfold Input.skipAccounts
    simp only [hkNe, ↓reduceDIte]
    have hNext : (k - 1).toNat = m := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le k 1 (UInt64.le_iff_toNat_le.mpr (by omega)), h1, kNat]
      omega
    exact CpiFree.bind (ewo_cpiFree_nextCursor p) (fun next => ih next (k - 1) hNext)

private theorem ewo_cpiFree_parseIxOnly (input : Ptr) : CpiFree (Input.parseIxOnly input) := by
  unfold Input.parseIxOnly
  refine CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (ewo_cpiFree_skipAccounts _ _) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ => CpiFree.pure _

/-- Exact pre-CPI header/pinning prefix of `Percolator.EwmaOracle.handleCrank`. -/
def ewoCrankPre (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × AccountView × UInt8) := do
  let (n, cfg, _, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let mkt      ← AccountView.nextCursor cfg
  let liveFeed ← AccountView.nextCursor mkt
  let ewoPda   ← AccountView.nextCursor liveFeed
  let percProg ← AccountView.nextCursor ewoPda
  SolanaM.require ((← rawLoadU8 cfg) == ABI.nonDupMarker &&
                   (← rawLoadU8 mkt) == ABI.nonDupMarker &&
                   (← rawLoadU8 liveFeed) == ABI.nonDupMarker &&
                   (← rawLoadU8 ewoPda) == ABI.nonDupMarker &&
                   (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == EwoOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr cfg
  SolanaM.require ((← loadU32 d EwoOff.magic) == MAGIC_EWMA_ORACLE) PErr.invalidMagic
  let st ← loadU8 d EwoOff.state
  SolanaM.require (st == STATE_LIVE || st == STATE_SETTLING) EErr.terminated
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (d + EwoOff.percProg)) OErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt) (d + EwoOff.market)) PErr.marketMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  return (cfg, mkt, liveFeed, ewoPda, percProg, st)

/-- Exact post-guard suffix of `Percolator.EwmaOracle.handleCrank`. -/
def ewoCrankPost
    (r : AccountView × AccountView × AccountView × AccountView × AccountView × UInt8) :
    SolanaM Unit := do
  let (cfg, mkt, liveFeed, ewoPda, percProg, st) := r
  let d := AccountView.dataPtr cfg
  let mData := AccountView.dataPtr mkt
  let (curSlot, curTs) ← getClockSlotAndTs
  let curMark    ← loadU64 mData MktOff.markPrice
  let lastSlot   ← loadU64 mData MktOff.lastOracleSlot
  let rawMaxMove ← loadU64 mData MktOff.maxMoveBps
  let oiL        ← loadU64 mData MktOff.oiLong
  let oiS        ← loadU64 mData MktOff.oiShort
  let rL         ← loadU64 mData MktOff.rawBasisLong
  let rS         ← loadU64 mData MktOff.rawBasisShort
  let isEmpty    := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  let effMaxMove := if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
  let maxAllowed ← mulDiv64 curMark effMaxMove BPS_DEN
  let bump       ← loadU8 d EwoOff.pdaBump
  if st == STATE_SETTLING then
    let target ← loadU64 d EwoOff.settledPrice
    let nextMark := computeSettleStepU64 curMark target maxAllowed isEmpty
    cpiUpdateOracle cfg mkt ewoPda percProg nextMark bump
    storeU64 d EwoOff.ewmaPrice     nextMark
    storeU64 d EwoOff.lastCrankSlot curSlot
    if nextMark == target then
      storeU8 d EwoOff.state STATE_TERMINATED
  else
    let feedKind   ← loadU8  d EwoOff.feedKind
    let flags      ← loadU8  d EwoOff.flags
    let maxAge     ← loadU64 d EwoOff.maxFeedAge
    let maxConfBps ← loadU64 d EwoOff.maxConfBps
    let (rawP, rawC) ← parseOracleFeed liveFeed
      (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner) (d + EwoOff.liveFeedId)
      feedKind ((flags &&& FLAG_PIN_LIVE_FID) != 0) true maxAge curSlot curTs
    let liveConfOk : Bool ← if rawP > 0 then do
        let maxC ← mulDiv64 rawP maxConfBps BPS_DEN
        pure (rawC <= maxC)
      else pure false
    let nextMark ← if rawP > 0 && liveConfOk then do
        let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
        pure (computeSettleStepU64 curMark flooredP maxAllowed isEmpty)
      else if isEmpty then
        SolanaM.fail OErr.feedStale
      else do
        let premBiased ← loadU64 mData MktOff.premiumEwma
        if premBiased == 0 || premBiased == PREM_ZERO then
          pure curMark
        else
          let premUp  := premBiased > PREM_ZERO
          let premMag := if premUp then premBiased - PREM_ZERO else PREM_ZERO - premBiased
          let maxPremE6 := rawMaxMove * 100
          let premClamped := if premMag < maxPremE6 then premMag else maxPremE6
          let decaySlots  ← loadU64 d EwoOff.decaySlots
          let horizon     ← loadU64 d EwoOff.markHorizonSlots
          let dtRaw := if curSlot > lastSlot then curSlot - lastSlot else 0
          let dt    := if dtRaw < decaySlots then dtRaw else decaySlots
          let step1    ← mulDiv64 curMark premClamped POS_SCALE
          let rawNudge ← mulDiv64 step1 dt horizon
          let nudge    := if rawNudge < maxAllowed then rawNudge else maxAllowed
          let cand     := if premUp then
              let up := curMark + nudge
              if up <= MAX_PRICE then up else MAX_PRICE
            else
              if curMark > nudge + BPS_DEN then curMark - nudge else BPS_DEN
          let ahBandBps ← loadU16 d EwoOff.ahBandBps
          if ahBandBps == 0 then
            pure cand
          else
            let lastLive ← loadU64 d EwoOff.lastLivePrice
            let bandDelta ← mulDiv64 lastLive ahBandBps.toUInt64 BPS_DEN
            pure (clampAfterHoursBandU64 curMark cand lastLive bandDelta ahBandBps premUp)
    if !(rawP > 0 && liveConfOk) && !isEmpty then
      SolanaM.require (nextMark != curMark) OErr.feedStale
    cpiUpdateOracle cfg mkt ewoPda percProg nextMark bump
    storeU64 d EwoOff.ewmaPrice     nextMark
    storeU64 d EwoOff.lastCrankSlot curSlot
    if rawP > 0 && liveConfOk then
      let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
      storeU64 d EwoOff.lastLivePrice flooredP

theorem ewo_handleCrank_eq_pre_bind_post (input : Ptr) :
    Percolator.EwmaOracle.handleCrank input = (ewoCrankPre input >>= ewoCrankPost) := by
  unfold Percolator.EwmaOracle.handleCrank ewoCrankPre ewoCrankPost
  simp only [ewo_bind_assoc, ewo_pure_bind]

theorem cpiFree_ewoCrankPre (input : Ptr) : CpiFree (ewoCrankPre input) := by
  unfold ewoCrankPre
  refine CpiFree.bind (ewo_cpiFree_parseIxOnly input) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (ewo_cpiFree_nextCursor _) fun _ =>
    CpiFree.bind (ewo_cpiFree_nextCursor _) fun _ =>
    CpiFree.bind (ewo_cpiFree_nextCursor _) fun _ =>
    CpiFree.bind (ewo_cpiFree_nextCursor _) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.pubkeyEq _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.dataLen _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.loadU32 _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.loadU8 _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.pubkeyEq _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.pubkeyEq _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.pubkeyEq _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.dataLen _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.loadU32 _ _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.pure _

theorem ewoCrankPre_ok_facts
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {cpiH : VerifyCpiHandler}
    {r : AccountView × AccountView × AccountView × AccountView × AccountView × UInt8}
    {u : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hOk : ewoCrankPre ACC_MEM_LO
      { serializeTx c ms sg ix pid with cpiHandler := cpiH } = .ok r u) :
    ∃ cfg mkt liveFeed ewoPda percProg rest,
      ∃ hMs : ms = cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest,
      u = { serializeTx c ms sg ix pid with cpiHandler := cpiH } ∧
      r = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0,
           accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1,
           accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2,
           accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3,
           accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4,
           (readEwma (c.acctOrEmpty cfg.key).data).state) ∧
      ((txAccSpecs c ms sg)[0]'(by rw [txAccSpecs_length, hMs]
                                   simp)).isDup = false ∧
      ((txAccSpecs c ms sg)[1]'(by rw [txAccSpecs_length, hMs]
                                   simp)).isDup = false ∧
      ((txAccSpecs c ms sg)[2]'(by rw [txAccSpecs_length, hMs]
                                   simp)).isDup = false ∧
      ((txAccSpecs c ms sg)[3]'(by rw [txAccSpecs_length, hMs]
                                   simp)).isDup = false ∧
      ((txAccSpecs c ms sg)[4]'(by rw [txAccSpecs_length, hMs]
                                   simp)).isDup = false ∧
      metaIsWritable ms cfg.key = true ∧
      (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      let e0 := readEwma (c.acctOrEmpty cfg.key).data
      e0.magic = MAGIC_EWMA_ORACLE ∧
      (e0.state = STATE_LIVE ∨ e0.state = STATE_SETTLING) ∧
      percProg.key = e0.percProg ∧
      mkt.key = e0.market ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat ∧
      byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat = MAGIC_MARKET := by
  have hStPre : StateEq (ewoCrankPre ACC_MEM_LO) := by
    have hNC : ∀ v, StateEq (AccountView.nextCursor v) := fun v => by
      unfold StateEq
      intro s a u h
      exact ((nextCursor_ok_iff v a s u).mp h).1
    have hSkip : ∀ (p : Ptr) (k : UInt64), StateEq (Input.skipAccounts p k) := by
      intro p k
      induction kNat : k.toNat generalizing p k with
      | zero =>
        have hk0 : k = 0 := UInt64.toNat_inj.mp (kNat.trans rfl)
        subst hk0
        unfold Input.skipAccounts
        simp only [↓reduceDIte]
        exact StateEq.pure _
      | succ m ih =>
        have hkNe : k ≠ 0 := fun h => by
          subst h
          simp at kNat
        unfold Input.skipAccounts
        simp only [hkNe, ↓reduceDIte]
        have hNext : (k - 1).toNat = m := by
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [UInt64.toNat_sub_of_le k 1 (UInt64.le_iff_toNat_le.mpr (by omega)), h1, kNat]
          omega
        exact StateEq.bind (hNC p) (fun next => ih next (k - 1) hNext)
    have hP : StateEq (Input.parseIxOnly ACC_MEM_LO) := by
      unfold Input.parseIxOnly
      exact StateEq.bind (StateEq.rawLoadU64 _) fun _ =>
        StateEq.bind (hSkip _ _) fun _ => StateEq.bind (StateEq.rawLoadU64 _) fun _ => StateEq.pure _
    have hR8 : ∀ p, StateEq (rawLoadU8 p) := fun p => by
      unfold StateEq
      intro _ _ _ h
      cases h
      rfl
    unfold ewoCrankPre
    exact StateEq.bind hP fun _ => StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (hNC _) fun _ => StateEq.bind (hNC _) fun _ =>
      StateEq.bind (hNC _) fun _ => StateEq.bind (hNC _) fun _ =>
      StateEq.bind (hR8 _) fun _ => StateEq.bind (hR8 _) fun _ =>
      StateEq.bind (hR8 _) fun _ => StateEq.bind (hR8 _) fun _ =>
      StateEq.bind (hR8 _) fun _ => StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.bind (hR8 _) fun _ => StateEq.pure _) fun _ =>
      StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.pubkeyEq _ _) fun _ => StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.dataLen _) fun _ => StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.loadU32 _ _) fun _ => StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.loadU8 _ _) fun _ => StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.pubkeyEq _ _) fun _ => StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.pubkeyEq _ _) fun _ => StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.pubkeyEq _ _) fun _ => StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.dataLen _) fun _ => StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.loadU32 _ _) fun _ => StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.pure _
  have hUEq : u = { serializeTx c ms sg ix pid with cpiHandler := cpiH } := hStPre.elim hOk
  have hv := hB.valid_input_withCpi pid cpiH
  have hSpLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  unfold ewoCrankPre at hOk
  obtain ⟨⟨n, cfgP, ixS, progIdP⟩, hParse, hOk⟩ := step_parseIxOnly hOk
  rw [parseIxOnly_withCpi (pid := pid) (cpiH := cpiH) hB] at hParse
  cases hParse
  svm_symexec hOk
  have hLenGe5 : 5 ≤ ms.length := length_ge_of_u64 hB (by decide) hreq
  rcases ms with _ | ⟨cfg, _ | ⟨mkt, _ | ⟨liveFeed, _ | ⟨ewoPda, _ | ⟨percProg, rest⟩⟩⟩⟩⟩
  · simp at hLenGe5
  · simp at hLenGe5
  · simp at hLenGe5
  · simp at hLenGe5
  · simp at hLenGe5
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 0) (by simp)] at hcursor
  cases hcursor
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 1) (by simp)] at hcursor_1
  cases hcursor_1
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 2) (by simp)] at hcursor_2
  cases hcursor_2
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 3) (by simp)] at hcursor_3
  cases hcursor_3
  have hnd0 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[0]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.1.1.1
  have hnd1 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[1]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.1.1.2
  have hnd2 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[2]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.1.2
  have hnd3 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[3]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.2
  have hnd4 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[4]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.2
  have hI0 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 0) (by simp) hnd0
  have hI1 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 1) (by simp) hnd1
  have hI4 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 4) (by simp) hnd4
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hI0 hI1 hI4
  have hCfgWrt : metaIsWritable (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      cfg.key = true := by
    simp only [ewo_withCpi_readU8] at hreq_2
    exact hI0.2.2.2.2.2.2.2.2.1.mp hreq_2
  have hCfgOwn : (c.acctOrEmpty cfg.key).owner = pid := by
    simp only [ewo_withCpi_readPubkey] at hreq_3
    rw [hI0.2.2.2.2.1, serializeTx_progId_eq c _ sg ix pid hB] at hreq_3
    exact hreq_3
  have hCfgSz : (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat := by
    simp only [ewo_withCpi_readU64] at hreq_4
    rw [hI0.2.2.2.2.2.2.1] at hreq_4
    have hT := congrArg UInt64.toNat hreq_4
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hI0.2.1
                                                  omega)] at hT
    exact hT
  have hCfgMag : (readEwma (c.acctOrEmpty cfg.key).data).magic = MAGIC_EWMA_ORACLE := by
    simp only [ewo_withCpi_readU32] at hreq_5
    have hR := serializeTx_slot_readU32 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 0 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.magic] using hR.symm.trans hreq_5
  have hStVal : ({ serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid with
      cpiHandler := cpiH }).readU8 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.state) =
      (readEwma (c.acctOrEmpty cfg.key).data).state := by
    simp only [ewo_withCpi_readU8]
    have hR := serializeTx_slot_readU8 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 4 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.state] using hR
  have hCfgSt : (readEwma (c.acctOrEmpty cfg.key).data).state = STATE_LIVE ∨
      (readEwma (c.acctOrEmpty cfg.key).data).state = STATE_SETTLING := by
    rw [hStVal] at hreq_6
    exact hreq_6
  have hPercPin : percProg.key = (readEwma (c.acctOrEmpty cfg.key).data).percProg := by
    simp only [ewo_withCpi_readPubkey] at hreq_7
    have hR := serializeTx_slot_readPubkey c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 16 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simp only [List.getElem_cons_zero] at hR
    rw [hI4.2.2.2.1, show EwoOff.percProg = UInt64.ofNat 16 from rfl, hR] at hreq_7
    exact hreq_7
  have hMktPin : mkt.key = (readEwma (c.acctOrEmpty cfg.key).data).market := by
    simp only [ewo_withCpi_readPubkey] at hreq_8
    have hR := serializeTx_slot_readPubkey c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 48 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simp only [List.getElem_cons_zero] at hR
    rw [hI1.2.2.2.1, show EwoOff.market = UInt64.ofNat 48 from rfl, hR] at hreq_8
    exact hreq_8
  have hMktOwn : (c.acctOrEmpty mkt.key).owner = percProg.key := by
    simp only [ewo_withCpi_readPubkey] at hreq_9
    rw [hI1.2.2.2.2.1, hI4.2.2.2.1] at hreq_9
    exact hreq_9
  have hMktSz : (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat := by
    simp only [ewo_withCpi_readU64] at hreq_10
    rw [hI1.2.2.2.2.2.2.1] at hreq_10
    have hT := congrArg UInt64.toNat hreq_10
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hI1.2.1
                                                  omega)] at hT
    exact hT
  have hMktMag : byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat =
      MAGIC_MARKET := by
    simp only [ewo_withCpi_readU32] at hreq_11
    have hR := serializeTx_slot_readU32 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 1) (by simp) hnd1 0 (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hR
    simpa [MktOff.magic] using hR.symm.trans hreq_11
  have hREq : r = (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0,
      accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1,
      accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2,
      accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3,
      accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 4,
      (readEwma (c.acctOrEmpty cfg.key).data).state) := by
    rw [hret, hStVal]
  exact ⟨cfg, mkt, liveFeed, ewoPda, percProg, rest, rfl, hUEq, hREq, hnd0, hnd1, hnd2, hnd3, hnd4,
    hCfgWrt, hCfgOwn, hCfgSz, hCfgMag, hCfgSt, hPercPin, hMktPin, hMktOwn, hMktSz, hMktMag⟩

theorem ewo_tail_preserves_cpi {d : Ptr} {nextMark : UInt64} {inv : CpiInvocation}
    {s u : SvmState}
    (hDAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hDNW : d.toNat + 376 ≤ 2 ^ 64)
    (hTr : s.cpiTrace = [inv]) (hBufHi : inv.dataPtr.toNat + 18 ≤ ACC_MEM_LO.toNat)
    (hOp : s.readU8 inv.dataPtr = IxOp.updateOracle)
    (hNP : s.readU64 (inv.dataPtr + 1) = nextMark)
    (hFS : s.readU8 (inv.dataPtr + 9) = 0)
    (hFE : s.readU64 (inv.dataPtr + 10) = 0)
    (hTail : ∀ (p : UInt64 → UInt64 → SolanaM Unit),
      (∀ off v s1 s2, off.toNat + 8 ≤ 376 → p off v s1 = .ok () s2 →
        s2.cpiTrace = s1.cpiTrace ∧ ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → s2.mem x = s1.mem x) →
      u.cpiTrace = s.cpiTrace ∧
      ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → u.mem x = s.mem x) :
    u.cpiTrace = [inv] ∧
    u.readU8 inv.dataPtr = IxOp.updateOracle ∧
    u.readU64 (inv.dataPtr + 1) = nextMark ∧
    u.readU8 (inv.dataPtr + 9) = 0 ∧
    u.readU64 (inv.dataPtr + 10) = 0 := by
  obtain ⟨hTrU, hMemU⟩ := hTail (storeU64 d) fun off v s1 s2 hOff hSt => by
    have hPO : (d + off).toNat = d.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact storeU64_preserves_stack_and_cpiTrace (by omega) (by omega) hSt
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have h1 : (inv.dataPtr + 1).toNat = inv.dataPtr.toNat + 1 :=
    u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl
                             omega)
  have h9 : (inv.dataPtr + 9).toNat = inv.dataPtr.toNat + 9 :=
    u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl
                             omega)
  have h10 : (inv.dataPtr + 10).toNat = inv.dataPtr.toNat + 10 :=
    u64_add_toNat_noWrap (by have : (10 : UInt64).toNat = 10 := rfl
                             omega)
  refine ⟨hTrU.trans hTr, (hMemU inv.dataPtr (by omega)).trans hOp,
    (readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hMemU x (by omega)).trans hNP,
    (hMemU (inv.dataPtr + 9) (by omega)).trans hFS,
    (readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hMemU x (by omega)).trans hFE⟩

theorem ewo_crank_tail_settle_pres {d : Ptr} {nextMark curSlot target : UInt64}
    {s u : SvmState} (hDAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hDNW : d.toNat + 376 ≤ 2 ^ 64)
    (hOk : (do
      storeU64 d EwoOff.ewmaPrice nextMark
      storeU64 d EwoOff.lastCrankSlot curSlot
      if nextMark == target then storeU8 d EwoOff.state STATE_TERMINATED) s = .ok () u) :
    u.cpiTrace = s.cpiTrace ∧
    ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → u.mem x = s.mem x := by
  obtain ⟨_, s1, h1, hOk⟩ := step_bind hOk
  obtain ⟨_, s2, h2, hOk⟩ := step_bind hOk
  have hP1 := storeU64_preserves_stack_and_cpiTrace
    (by rw [u64_add_toNat_noWrap (by have : EwoOff.ewmaPrice.toNat = 336 := rfl
                                     omega)]
        omega)
    (by rw [u64_add_toNat_noWrap (by have : EwoOff.ewmaPrice.toNat = 336 := rfl
                                     omega)]
        have : EwoOff.ewmaPrice.toNat = 336 := rfl
        omega) h1
  have hP2 := storeU64_preserves_stack_and_cpiTrace
    (by rw [u64_add_toNat_noWrap (by have : EwoOff.lastCrankSlot.toNat = 352 := rfl
                                     omega)]
        omega)
    (by rw [u64_add_toNat_noWrap (by have : EwoOff.lastCrankSlot.toNat = 352 := rfl
                                     omega)]
        have : EwoOff.lastCrankSlot.toNat = 352 := rfl
        omega) h2
  split at hOk
  · have hP3 := storeU8_preserves_stack_and_cpiTrace
      (by rw [u64_add_toNat_noWrap (by have : EwoOff.state.toNat = 4 := rfl
                                       omega)]
          omega) hOk
    exact ⟨hP3.1.trans (hP2.1.trans hP1.1), fun x hx =>
      (hP3.2 x hx).trans ((hP2.2 x hx).trans (hP1.2 x hx))⟩
  · cases hOk
    exact ⟨hP2.1.trans hP1.1, fun x hx => (hP2.2 x hx).trans (hP1.2 x hx)⟩

theorem ewo_crank_tail_live_pres {d : Ptr} {nextMark curSlot rawP : UInt64}
    {liveConfOk : Bool} {s u : SvmState}
    (hDAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hDNW : d.toNat + 376 ≤ 2 ^ 64)
    (hOk : (do
      storeU64 d EwoOff.ewmaPrice nextMark
      storeU64 d EwoOff.lastCrankSlot curSlot
      if rawP > 0 && liveConfOk then
        let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
        storeU64 d EwoOff.lastLivePrice flooredP) s = .ok () u) :
    u.cpiTrace = s.cpiTrace ∧
    ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → u.mem x = s.mem x := by
  obtain ⟨_, s1, h1, hOk⟩ := step_bind hOk
  obtain ⟨_, s2, h2, hOk⟩ := step_bind hOk
  have hP1 := storeU64_preserves_stack_and_cpiTrace
    (by rw [u64_add_toNat_noWrap (by have : EwoOff.ewmaPrice.toNat = 336 := rfl
                                     omega)]
        omega)
    (by rw [u64_add_toNat_noWrap (by have : EwoOff.ewmaPrice.toNat = 336 := rfl
                                     omega)]
        have : EwoOff.ewmaPrice.toNat = 336 := rfl
        omega) h1
  have hP2 := storeU64_preserves_stack_and_cpiTrace
    (by rw [u64_add_toNat_noWrap (by have : EwoOff.lastCrankSlot.toNat = 352 := rfl
                                     omega)]
        omega)
    (by rw [u64_add_toNat_noWrap (by have : EwoOff.lastCrankSlot.toNat = 352 := rfl
                                     omega)]
        have : EwoOff.lastCrankSlot.toNat = 352 := rfl
        omega) h2
  split at hOk
  · have hP3 := storeU64_preserves_stack_and_cpiTrace
      (by rw [u64_add_toNat_noWrap (by have : EwoOff.lastLivePrice.toNat = 368 := rfl
                                       omega)]
          omega)
      (by rw [u64_add_toNat_noWrap (by have : EwoOff.lastLivePrice.toNat = 368 := rfl
                                       omega)]
          have : EwoOff.lastLivePrice.toNat = 368 := rfl
          omega) hOk
    exact ⟨hP3.1.trans (hP2.1.trans hP1.1), fun x hx =>
      (hP3.2 x hx).trans ((hP2.2 x hx).trans (hP1.2 x hx))⟩
  · cases hOk
    exact ⟨hP2.1.trans hP1.1, fun x hx => (hP2.2 x hx).trans (hP1.2 x hx)⟩

/-- Shared `parseOracleFeed` extraction for `EwmaOracle.handleCrank` in `STATE_LIVE`:
    extracts live-feed key/owner pinning, Pyth `liveFeedId` pinning, and Custom-feed
    freshness/price/conf facts whenever `rawP > 0`. -/
theorem ewo_live_parseOracleFeed_facts
    {c : Chain} {pid : Pubkey} {cfg mkt liveFeed ewoPda percProg : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {s1 : SvmState} {curSlot curTs rawP rawC : UInt64}
    (hB : AgaveTxBounds c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix)
    (hnd0 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[0]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hnd2 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[2]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hCfgSz : (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat)
    (hSlEq : curSlot = c.slot)
    (hS1Mem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      s1.mem x = (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid).mem x)
    (hPF : parseOracleFeed
      (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2)
      (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        EwoOff.liveFeed)
      (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        EwoOff.liveFeedOwner)
      (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        EwoOff.liveFeedId)
      (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.feedKind))
      ((s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.flags) &&&
        FLAG_PIN_LIVE_FID) != 0)
      true
      (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.maxFeedAge))
      curSlot curTs s1 = .ok (rawP, rawC) s1) :
    let e0 := readEwma (c.acctOrEmpty cfg.key).data
    liveFeed.key = e0.liveFeed ∧
    (c.acctOrEmpty liveFeed.key).owner = e0.liveFeedOwner ∧
    (e0.feedKind = FEED_PYTH_V2 → (e0.flags &&& FLAG_PIN_LIVE_FID) ≠ 0 →
      byteArrayReadPubkey (c.acctOrEmpty liveFeed.key).data PythOff.feedId.toNat =
        byteArrayReadPubkey (c.acctOrEmpty cfg.key).data EwoOff.liveFeedId.toNat) ∧
    (0 < rawP → e0.feedKind = FEED_CUSTOM →
      let f0 := readCustomFeed (c.acctOrEmpty liveFeed.key).data
      FeedOff.size.toNat ≤ (c.acctOrEmpty liveFeed.key).data.size ∧
      f0.magic = MAGIC_FEED ∧
      f0.publishSlot ≤ c.slot ∧
      (c.slot - f0.publishSlot) ≤ e0.maxFeedAge ∧
      0 < f0.price ∧ f0.price ≤ MAX_PRICE ∧
      rawP = f0.price ∧ rawC = f0.conf) ∧
    (rawP = 0 → e0.feedKind = FEED_CUSTOM →
      let f0 := readCustomFeed (c.acctOrEmpty liveFeed.key).data
      c.slot < f0.publishSlot ∨ e0.maxFeedAge < c.slot - f0.publishSlot) := by
  have hI0 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 0) (by simp) hnd0
  have hI2 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 2) (by simp) hnd2
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hI0 hI2
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h376 : EwoOff.size.toNat = 376 := rfl
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) (by omega)
  have hD2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) (by omega)
  have hK2 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) (by omega)
  have hO2 := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) (by omega)
  have hS1U32 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 →
      s1.readU32 p = (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
        sg ix pid).readU32 p := fun p hp hnw =>
    readU32_eq_of_inSpanNat hnw fun x hx => hS1Mem x (by unfold inSpanNat at hx
                                                         omega)
  have hS1U64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      s1.readU64 p = (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
        sg ix pid).readU64 p := fun p hp hnw =>
    readU64_eq_of_inSpanNat hnw fun x hx => hS1Mem x (by unfold inSpanNat at hx
                                                         omega)
  have hS1Pk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      readPubkey s1 p = readPubkey (serializeTx c
        (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid) p := fun p hp hnw =>
    readPubkey_eq_of_inSpanNat hnw fun x hx => hS1Mem x (by unfold inSpanNat at hx
                                                            omega)
  have hCfgR8 : ∀ off : Nat, off < 376 →
      s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) =
      byteArrayRead (c.acctOrEmpty cfg.key).data off := fun off ho => by
    have hPO : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat +
          88 + off := by
      rw [UInt64.toNat_add, hD0, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hR := serializeTx_slot_readU8 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 off (by simp only [List.getElem_cons_zero, hCfgSz]
                                                   omega)
    simp only [List.getElem_cons_zero] at hR
    exact (hS1Mem _ (by omega)).trans hR
  have hCfgR64 : ∀ off : Nat, off + 8 ≤ 376 →
      s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty cfg.key).data off := fun off ho => by
    have hPO : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat +
          88 + off := by
      rw [UInt64.toNat_add, hD0, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hR := serializeTx_slot_readU64 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 off (by simp only [List.getElem_cons_zero, hCfgSz]
                                                   omega)
    simp only [List.getElem_cons_zero] at hR
    exact (hS1U64 _ (by omega) (by omega)).trans hR
  have hCfgRPk : ∀ off : Nat, off + 32 ≤ 376 →
      readPubkey s1 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) =
      byteArrayReadPubkey (c.acctOrEmpty cfg.key).data off := fun off ho => by
    have hPO : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat +
          88 + off := by
      rw [UInt64.toNat_add, hD0, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hR := serializeTx_slot_readPubkey c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 off (by simp only [List.getElem_cons_zero, hCfgSz]
                                                   omega)
    simp only [List.getElem_cons_zero] at hR
    exact (hS1Pk _ (by omega) (by omega)).trans hR
  have hFkEq : s1.readU8 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.feedKind) =
      (readEwma (c.acctOrEmpty cfg.key).data).feedKind := hCfgR8 6 (by decide)
  have hFlEq : s1.readU8 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.flags) =
      (readEwma (c.acctOrEmpty cfg.key).data).flags := hCfgR8 8 (by decide)
  have hMAEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.maxFeedAge) =
      (readEwma (c.acctOrEmpty cfg.key).data).maxFeedAge := hCfgR64 272 (by decide)
  unfold parseOracleFeed at hPF
  svm_symexec hPF
  have hLFPin : liveFeed.key = (readEwma (c.acctOrEmpty cfg.key).data).liveFeed := by
    have h1 := hS1Pk _ (by rw [hK2]
                           omega) (by rw [hK2]
                                      omega)
    have h2 := hCfgRPk 80 (by decide)
    rw [show EwoOff.liveFeed = UInt64.ofNat 80 from rfl, h1, hI2.2.2.2.1, h2] at hreq
    exact hreq
  have hLFOwnPin : (c.acctOrEmpty liveFeed.key).owner =
      (readEwma (c.acctOrEmpty cfg.key).data).liveFeedOwner := by
    have h1 := hS1Pk _ (by rw [hO2]
                           omega) (by rw [hO2]
                                      omega)
    have h2 := hCfgRPk 112 (by decide)
    rw [show EwoOff.liveFeedOwner = UInt64.ofNat 112 from rfl, h1, hI2.2.2.2.2.1, h2] at hreq_1
    exact hreq_1
  have hFLen : s1.readU64 (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty liveFeed.key).data.size := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2 +
        ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    exact (hS1U64 _ (by omega) (by omega)).trans hI2.2.2.2.2.2.2.1
  refine ⟨hLFPin, hLFOwnPin, ?_, ?_, ?_⟩
  · intro hPy hPin
    have hNeC : (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.feedKind) ==
        FEED_CUSTOM) = false := by
      rw [hFkEq, hPy]
      rfl
    have hEqP : (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.feedKind) ==
        FEED_PYTH_V2) = true := by
      rw [hFkEq, hPy]
      rfl
    have hPinT : ((s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.flags) &&&
        FLAG_PIN_LIVE_FID) != 0) = true := by
      rw [hFlEq]
      exact bne_iff_ne.mpr hPin
    simp only [hNeC, Bool.false_eq_true, ↓reduceIte, hEqP, hPinT] at hPF
    svm_symexec hPF
    have hFSz : PythOff.minSize.toNat ≤ (c.acctOrEmpty liveFeed.key).data.size := by
      rw [hFLen] at hreq_2
      have hT := UInt64.le_iff_toNat_le.mp hreq_2
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hT
      exact hT
    have hPSz : PythOff.minSize.toNat = 133 := rfl
    have hFIdOff : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) + PythOff.feedId).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2).toNat +
          88 + 41 := by
      have h41 : PythOff.feedId.toNat = 41 := rfl
      rw [UInt64.toNat_add, hD2, h41, Nat.mod_eq_of_lt (by omega)]
    have hR := serializeTx_slot_readPubkey c
      (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid hB (j := 2) (by simp) hnd2
      41 (by simp only [List.getElem_cons_succ, List.getElem_cons_zero]
             omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hR
    have h1 : readPubkey s1 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) + PythOff.feedId) =
        byteArrayReadPubkey (c.acctOrEmpty liveFeed.key).data PythOff.feedId.toNat := by
      have hA := hS1Pk _ (by rw [hFIdOff]
                             omega) (by rw [hFIdOff]
                                        omega)
      rw [show PythOff.feedId = UInt64.ofNat 41 from rfl] at hA ⊢
      exact hA.trans hR
    have h2 := hCfgRPk 144 (by decide)
    rw [show EwoOff.liveFeedId = UInt64.ofNat 144 from rfl, h1, h2] at hreq_5
    exact hreq_5
  · intro hPosRaw hCust
    have hFkT : (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.feedKind) ==
        FEED_CUSTOM) = true := by
      rw [hFkEq, hCust]
      rfl
    simp only [hFkT, ↓reduceIte] at hPF
    svm_symexec hPF
    have hFSzGe : FeedOff.size.toNat ≤ (c.acctOrEmpty liveFeed.key).data.size := by
      rw [hFLen] at hreq_2
      have hT := UInt64.le_iff_toNat_le.mp hreq_2
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hT
      exact hT
    have hFSz : FeedOff.size.toNat = 32 := rfl
    have hFOff : ∀ off : Nat, off + 8 ≤ 32 →
        (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) + UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2).toNat +
          88 + off := fun off ho => by
      rw [UInt64.toNat_add, hD2, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hFMag : (readCustomFeed (c.acctOrEmpty liveFeed.key).data).magic = MAGIC_FEED := by
      have h1 := hS1U32 _ (by rw [hFOff 0 (by decide)]
                              omega) (by rw [hFOff 0 (by decide)]
                                         omega)
      have h2 := serializeTx_slot_readU32 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
        sg ix pid hB (j := 2) (by simp) hnd2 0 (by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
      simpa [readCustomFeed, FeedOff.magic] using (h1.trans h2).symm.trans hreq_3
    have hFR64 : ∀ off : Nat, off + 8 ≤ 32 →
        s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) + UInt64.ofNat off) =
        byteArrayReadU64 (c.acctOrEmpty liveFeed.key).data off := fun off ho => by
      have hR := serializeTx_slot_readU64 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
        sg ix pid hB (j := 2) (by simp) hnd2 off (by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hR
      exact (hS1U64 _ (by rw [hFOff off ho]
                          omega) (by rw [hFOff off ho]
                                     omega)).trans hR
    split at hPF
    · simp only [Pure.pure, SolanaM.pure] at hPF
      cases hPF
      exact absurd hPosRaw (by decide)
    · rename_i hNotStale
      svm_symexec hPF
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
        Classical.not_not] at hNotStale
      have hFPriceEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) + FeedOff.price) =
          (readCustomFeed (c.acctOrEmpty liveFeed.key).data).price := hFR64 8 (by decide)
      have hFConfEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) + FeedOff.conf) =
          (readCustomFeed (c.acctOrEmpty liveFeed.key).data).conf := hFR64 16 (by decide)
      have hFSlotEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) + FeedOff.publishSlot) =
          (readCustomFeed (c.acctOrEmpty liveFeed.key).data).publishSlot := hFR64 24 (by decide)
      exact ⟨hFSzGe, hFMag, by simpa [hSlEq, hFSlotEq, ge_iff_le] using hNotStale.1,
        by simpa [hSlEq, hFSlotEq, hMAEq] using hNotStale.2,
        hFPriceEq ▸ hreq_4.1, hFPriceEq ▸ hreq_4.2,
        (congrArg Prod.fst hret).trans hFPriceEq,
        (congrArg Prod.snd hret).trans hFConfEq⟩
  · intro hRaw0 hCust
    have hFkT : (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.feedKind) ==
        FEED_CUSTOM) = true := by
      rw [hFkEq, hCust]
      rfl
    simp only [hFkT, ↓reduceIte] at hPF
    svm_symexec hPF
    have hFSzGe : FeedOff.size.toNat ≤ (c.acctOrEmpty liveFeed.key).data.size := by
      rw [hFLen] at hreq_2
      have hT := UInt64.le_iff_toNat_le.mp hreq_2
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hT
      exact hT
    have hFSz : FeedOff.size.toNat = 32 := rfl
    have hFOff : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) +
        UInt64.ofNat 24).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2).toNat +
          88 + 24 := by
      rw [UInt64.toNat_add, hD2, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hFSlotEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) + FeedOff.publishSlot) =
        (readCustomFeed (c.acctOrEmpty liveFeed.key).data).publishSlot := by
      have hR := serializeTx_slot_readU64 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
        sg ix pid hB (j := 2) (by simp) hnd2 24 (by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hR
      exact (hS1U64 _ (by rw [show FeedOff.publishSlot = UInt64.ofNat 24 from rfl, hFOff]
                          omega)
                      (by rw [show FeedOff.publishSlot = UInt64.ofNat 24 from rfl, hFOff]
                          omega)).trans hR
    split at hPF
    · rename_i hStale
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        ge_iff_le] at hStale
      rw [hSlEq, hFSlotEq, hMAEq] at hStale
      rcases hStale with h1 | h2
      · left
        exact UInt64.lt_iff_toNat_lt.mpr (by
          have := mt UInt64.le_iff_toNat_le.mpr h1
          omega)
      · right
        exact UInt64.lt_iff_toNat_lt.mpr (by
          have := mt UInt64.le_iff_toNat_le.mpr h2
          omega)
    · svm_symexec hPF
      have hPosEq : rawP = s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2) + FeedOff.price) :=
        congrArg Prod.fst hret
      have hPos : 0 < rawP := hPosEq.symm ▸ hreq_4.1
      exact absurd (hRaw0 ▸ hPos) (UInt64.lt_irrefl 0)

end Percolator.Oracles.Proofs
