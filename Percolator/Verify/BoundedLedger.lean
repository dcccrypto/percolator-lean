/-
  Percolator.Verify.BoundedLedger
  **Non-Tautological P12 (Bounded Active-User Equity Ledger) & P10 ("No One Trades For You")**:

  Directly on compiled `Percolator.Program` handlers (ALL 24 opcodes + arbitrary external Op 23
  matchers under `CpiPolicy`), lifted over multi-transaction `ChainBridge.PercolatorBoundedTrace`
  (ZERO `hMatcherLaw`, ZERO `hNoDup`, ZERO `allLegsEmpty`!).

  Closes the critique of `UserLedger.lean`'s unconstrained `capDelta : Int`:
    - `BoundedStepEvent` has 11 concrete constructors and ZERO arbitrary `capDelta : Int` fields!
    - `.noop`: bit-identical `pKey.data` (or owner-signed Op 22 with `ΔtotalCap = 0` & all 8 legs identical).
    - `.deposit amt`: `0 < amt`, exact `totalCap' = totalCap + amt`, all 8 legs bit-identical.
    - `.withdraw amt`: `u ∈ signers`, `0 < amt`, exact `totalCap' + amt = totalCap`, `totalIm ≤ totalCap'`,
      all 8 legs bit-identical.
    - `.refreshLeg mktKey slotIdx`: active leg on `mktKey`, `status ∈ {ACTIVE, WINDDOWN}`, P1 firewall bound
      `totalCap - (freeCap + leg.lockedMm) ≤ totalCap'`, and all other 7 legs bit-identical.
    - `.signedTrade mktKey`: explicit `u ∈ signers` and `status ∈ {ACTIVE, WINDDOWN}`.
    - `.matcherTrade isTaker matcherCtxKey k`: taker `u ∈ signers` OR LP opted-in `matcherCtx = matcherCtxKey ≠ 0`,
      `1 ≤ k ≤ 8` (paired with `T3.validateMatcherLeg_enforces_limit` & `T3.applyExecSpread_exact_clamp_and_zero_sum`).
    - `.liquidation mktKey slotIdx liqFee`: active leg on `mktKey`, `STATUS_ACTIVE`, compiled unhealthy
      trigger (`shortfall > 0 ∨ eq < cachedMm`) + exact `liqFee = liqFeeFormula ... ≤ min(maxFee, availCap)`,
      P1 firewall bound `totalCap - (freeCap + leg.lockedMm) ≤ totalCap'`, and all other 7 legs bit-identical.
    - `.clearDeadLeg mktKey slotIdx`: active leg on `mktKey`, `status ∈ {ACTIVE, WINDDOWN}`, dead-side `oi = 0`,
      P1 firewall bound `totalCap - (freeCap + leg.lockedMm) ≤ totalCap'`, and all other 7 legs bit-identical.
    - `.forceClosePair mktKey slotIdx`: active leg on `mktKey`, `STATUS_WINDDOWN ∧ windDownSlot + exitWindow ≤ slot`,
      P1 firewall bound `totalCap - (freeCap + leg.lockedMm) ≤ totalCap'`, and all other 7 legs bit-identical.
    - `.claimResolved mktKey slotIdx payout`: active leg on `mktKey`, `STATUS_RESOLVED`, exact pro-rata
      `payout = if resDen = 0 then 0 else (posPnl * resNum) / resDen`, `totalCap' = totalCap + payout`,
      and all other 7 legs bit-identical.
    - `.closedFlat`: `u ∈ signers ∧ totalCap = 0 ∧ totalCap' = 0`.

  STRICTLY PURE KERNEL LEAN 4:
  - ZERO `sorry`, ZERO warnings, ZERO `maxHeartbeats` / `maxRecDepth` bumps,
  - Strictly `[propext, Classical.choice, Quot.sound]`,
  - ZERO unconstrained existential variables (`Hygiene.auditNamespace` clean).
-/
import Percolator.Verify.UserLedger
import Percolator.Verify.U4U6Compiled
import Percolator.Verify.WithdrawAndExit

namespace Percolator.Verify.BoundedLedger

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainCommit Percolator.Verify.ChainLift
open Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpSplSwaps Percolator.Verify.ChainOpInsSwaps Percolator.Verify.ChainOp12Swap
open Percolator.Verify.ChainBridge
open Percolator.Verify.UserLedger

/-! ===========================================================================
    SECTION 1: CHAIN FIELD READERS, `BoundedStepEvent`, `BoundedEventValid`,
               `BoundedTraceEntry`, AND `BoundedLedgerChain`
    =========================================================================== -/

/-- Total portfolio initial margin (`PflOff.totalIm`) of portfolio `pKey` on `Chain`. -/
def chainPflTotalIm (c : Chain) (pKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pKey).data PflOff.totalIm.toNat).toNat

/-- Isolated per-leg locked maintenance margin (`LegOff.lockedMm`) of leg `idx` in `pKey` on `Chain`. -/
def chainPflLegLockedMm (c : Chain) (pKey : Pubkey) (idx : Nat) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pKey).data
    (PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + LegOff.lockedMm.toNat)).toNat

/-- Position side (`LegOff.side`) of leg `idx` in `pKey` on `Chain`. -/
def chainPflLegSide (c : Chain) (pKey : Pubkey) (idx : Nat) : UInt8 :=
  byteArrayRead (c.acctOrEmpty pKey).data
    (PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + LegOff.side.toNat)

/-- All 104 bytes (`PflOff.legStride`) of leg slot `idx` in portfolio `pKey` are bit-identical between `c₁` and `c₂`. -/
def chainPflLegBytesEq (c₁ c₂ : Chain) (pKey : Pubkey) (idx : Nat) : Prop :=
  ∀ off : Nat, off < PflOff.legStride.toNat →
    byteArrayRead (c₂.acctOrEmpty pKey).data
      (PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + off) =
    byteArrayRead (c₁.acctOrEmpty pKey).data
      (PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + off)

/-- All 8 leg slots (`0..7`, every single byte of `[144..976)`) of portfolio `pKey` are bit-identical. -/
def chainPflAllLegsBytesEq (c₁ c₂ : Chain) (pKey : Pubkey) : Prop :=
  ∀ idx : Nat, idx < MAX_LEGS.toNat → chainPflLegBytesEq c₁ c₂ pKey idx

/-- Market lifecycle status byte (`MktOff.status`) on `Chain`. -/
def chainMktStatus (c : Chain) (mktKey : Pubkey) : UInt8 :=
  byteArrayRead (c.acctOrEmpty mktKey).data MktOff.status.toNat

/-- Market wind-down start slot (`MktOff.windDownSlot`) on `Chain`. -/
def chainMktWindDownSlot (c : Chain) (mktKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mktKey).data MktOff.windDownSlot.toNat).toNat

/-- Market wind-down exit window (`MktOff.exitWindow`) on `Chain`. -/
def chainMktExitWindow (c : Chain) (mktKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mktKey).data MktOff.exitWindow.toNat).toNat

/-- Market resolved pro-rata numerator (`MktOff.resolvedNum`) on `Chain`. -/
def chainMktResolvedNum (c : Chain) (mktKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mktKey).data MktOff.resolvedNum.toNat).toNat

/-- Market resolved pro-rata denominator (`MktOff.resolvedDen`) on `Chain`. -/
def chainMktResolvedDen (c : Chain) (mktKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mktKey).data MktOff.resolvedDen.toNat).toNat

/-- Market trade fee in bps (`MktOff.tradeFeeBps`) on `Chain`. -/
def chainMktTradeFeeBps (c : Chain) (mktKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mktKey).data MktOff.tradeFeeBps.toNat).toNat

/-- Market reward share in bps (`MktOff.rewardBps`) on `Chain`. -/
def chainMktRewardBps (c : Chain) (mktKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mktKey).data MktOff.rewardBps.toNat).toNat

/-- Market long open interest (`MktOff.oiLong`) on `Chain`. -/
def chainMktOiLong (c : Chain) (mktKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mktKey).data MktOff.oiLong.toNat).toNat

/-- Market short open interest (`MktOff.oiShort`) on `Chain`. -/
def chainMktOiShort (c : Chain) (mktKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mktKey).data MktOff.oiShort.toNat).toNat

theorem chainPflLegBytesEq_refl (c : Chain) (pKey : Pubkey) (idx : Nat) :
    chainPflLegBytesEq c c pKey idx :=
  fun _ _ => rfl

theorem chainPflAllLegsBytesEq_refl (c : Chain) (pKey : Pubkey) :
    chainPflAllLegsBytesEq c c pKey :=
  fun _ _ _ _ => rfl

theorem chainPflAllLegsBytesEq_of_data_eq {c₁ c₂ : Chain} {pKey : Pubkey}
    (h : (c₂.acctOrEmpty pKey).data = (c₁.acctOrEmpty pKey).data) :
    chainPflAllLegsBytesEq c₁ c₂ pKey :=
  fun _ _ _ _ => by rw [h]

theorem chainPflTotalCap_of_data_eq' {c₁ c₂ : Chain} {pKey : Pubkey}
    (h : (c₂.acctOrEmpty pKey).data = (c₁.acctOrEmpty pKey).data) :
    chainPflTotalCap c₂ pKey = chainPflTotalCap c₁ pKey := by
  unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked; rw [h]

/-- 11 concrete per-step event classes with ZERO arbitrary `capDelta : Int` fields! -/
inductive BoundedStepEvent where
  | noop
  | deposit (amt : Nat)
  | withdraw (amt : Nat)
  | refreshLeg (mktKey : Pubkey) (slotIdx : Nat)
  | signedTrade (mktKey : Pubkey)
  | matcherTrade (isTaker : Bool) (matcherCtxKey : Pubkey) (k : Nat)
  | liquidation (mktKey : Pubkey) (slotIdx : Nat) (liqFee : Nat)
  | clearDeadLeg (mktKey : Pubkey) (slotIdx : Nat)
  | forceClosePair (mktKey : Pubkey) (slotIdx : Nat)
  | claimResolved (mktKey : Pubkey) (slotIdx : Nat) (payout : Nat)
  | closedFlat
deriving Repr, DecidableEq

/-- Concrete compiled Op 12 unhealthy-trigger & liquidation-fee witness tied directly to the
    serialized pre-state `c₁` (via compiled `Program.getClockSlot`, `Program.settleAndRefreshLeg`,
    and `UserLpInvariants.liqFeeFormula`):
    - `sRef` is the exact post-refresh SVM state for `(df.dexKey, mktKey, pKey, slotIdx)` at `c₁.slot`,
    - Either `0 < shortfall` (bankruptcy) OR post-refresh `eq < legMm` (below maintenance margin),
    - `liqFee = UserLpInvariants.liqFeeFormula maxFee legMm eq availCap shortfall` EXACTLY
      with `liqFee ≤ maxFee ∧ liqFee ≤ availCap`! -/
def CompiledLiqTriggerAndFee (df : DeploymentFacts) (mktKey pKey : Pubkey)
    (slotIdx liqFee : Nat) (c₁ : Chain) : Prop :=
  ∃ (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (jd jm jp : Nat) (sClk sRef : SvmState)
    (shortfall rawClose freeCap legLock legMm posPnl availCap eq markP adlSide closeEff notional maxFee : UInt64),
    let sPre := serializeTx c₁ metas signers ix df.percProgId
    let specs := txAccSpecs c₁ metas signers
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jd)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jm)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jp)
    let lp := Program.legPtrAt fData (UInt64.ofNat slotIdx)
    ∃ (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length),
      (metas[jd]'hjd).key = df.dexKey ∧
      (metas[jm]'hjm).key = mktKey ∧
      (metas[jp]'hjp).key = pKey ∧
      Program.getClockSlot sPre = .ok c₁.slot sClk ∧
      Program.settleAndRefreshLeg dData mData fData (UInt64.ofNat slotIdx) c₁.slot false true sClk = .ok shortfall sRef ∧
      freeCap = sRef.readU64 (fData + PflOff.capital) ∧
      legLock = sRef.readU64 (lp + LegOff.lockedMm) ∧
      legMm   = sRef.readU64 (lp + LegOff.cachedMm) ∧
      posPnl  = sRef.readU64 (lp + LegOff.posPnl) ∧
      availCap.toNat = freeCap.toNat + legLock.toNat ∧
      eq.toNat = availCap.toNat + posPnl.toNat ∧
      (0 < shortfall.toNat ∨ eq.toNat < legMm.toNat) ∧
      markP = sRef.readU64 (mData + MktOff.markPrice) ∧
      adlSide = sRef.readU64 (mData + (if sClk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)) ∧
      rawClose.toNat ≤ (sClk.readU64 (lp + LegOff.rawBasis)).toNat ∧
      closeEff.toNat = (rawClose.toNat * adlSide.toNat) / ADL_ONE.toNat ∧
      notional.toNat = (closeEff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ∧
      maxFee.toNat = (notional.toNat * (sRef.readU64 (mData + MktOff.liqFeeBps)).toNat) / BPS_DEN.toNat ∧
      liqFee = UserLpInvariants.liqFeeFormula maxFee.toNat legMm.toNat eq.toNat availCap.toNat shortfall.toNat ∧
      liqFee ≤ maxFee.toNat ∧ liqFee ≤ availCap.toNat

/-- Non-tautological per-step validity predicate tying EVERY `BoundedStepEvent` constructor
    to real on-chain bounds proved directly from compiled `Program.dispatch`. -/
def BoundedEventValid (df : DeploymentFacts) (u pKey : Pubkey)
    (signers : List Pubkey) (c₁ c₂ : Chain) : BoundedStepEvent → Prop
  | .noop =>
      (c₂.acctOrEmpty pKey).data = (c₁.acctOrEmpty pKey).data ∨
      (u ∈ signers ∧
       chainPflTotalCap c₂ pKey = chainPflTotalCap c₁ pKey ∧
       chainPflAllLegsBytesEq c₁ c₂ pKey)
  | .deposit amt =>
      0 < amt ∧
      chainPflTotalCap c₂ pKey = chainPflTotalCap c₁ pKey + amt ∧
      chainPflAllLegsBytesEq c₁ c₂ pKey
  | .withdraw amt =>
      u ∈ signers ∧
      0 < amt ∧
      chainPflTotalCap c₂ pKey + amt = chainPflTotalCap c₁ pKey ∧
      chainPflTotalIm c₁ pKey ≤ chainPflTotalCap c₂ pKey ∧
      chainPflAllLegsBytesEq c₁ c₂ pKey
  | .refreshLeg mktKey slotIdx =>
      slotIdx < MAX_LEGS.toNat ∧
      chainPflLegActive c₁ pKey slotIdx = true ∧
      chainPflLegMarket c₁ pKey slotIdx = mktKey ∧
      (chainMktStatus c₁ mktKey = STATUS_ACTIVE ∨ chainMktStatus c₁ mktKey = STATUS_WINDDOWN) ∧
      chainPflTotalCap c₁ pKey - (chainPflFreeCap c₁ pKey + chainPflLegLockedMm c₁ pKey slotIdx) ≤
        chainPflTotalCap c₂ pKey ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx → chainPflLegBytesEq c₁ c₂ pKey j)
  | .signedTrade mktKey =>
      u ∈ signers ∧
      (chainMktStatus c₁ mktKey = STATUS_ACTIVE ∨ chainMktStatus c₁ mktKey = STATUS_WINDDOWN)
  | .matcherTrade isTaker matcherCtxKey k =>
      ((isTaker = true ∧ u ∈ signers) ∨
       (isTaker = false ∧ chainPflMatcherCtx c₁ pKey = matcherCtxKey ∧ matcherCtxKey ≠ Pubkey.zero)) ∧
      1 ≤ k ∧ k ≤ MAX_LEGS.toNat
  | .liquidation mktKey slotIdx liqFee =>
      slotIdx < MAX_LEGS.toNat ∧
      chainPflLegActive c₁ pKey slotIdx = true ∧
      chainPflLegMarket c₁ pKey slotIdx = mktKey ∧
      chainMktStatus c₁ mktKey = STATUS_ACTIVE ∧
      CompiledLiqTriggerAndFee df mktKey pKey slotIdx liqFee c₁ ∧
      chainPflTotalCap c₁ pKey - (chainPflFreeCap c₁ pKey + chainPflLegLockedMm c₁ pKey slotIdx) ≤
        chainPflTotalCap c₂ pKey ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx → chainPflLegBytesEq c₁ c₂ pKey j)
  | .clearDeadLeg mktKey slotIdx =>
      slotIdx < MAX_LEGS.toNat ∧
      chainPflLegActive c₁ pKey slotIdx = true ∧
      chainPflLegMarket c₁ pKey slotIdx = mktKey ∧
      (chainMktStatus c₁ mktKey = STATUS_ACTIVE ∨ chainMktStatus c₁ mktKey = STATUS_WINDDOWN) ∧
      (chainPflLegSide c₁ pKey slotIdx = SIDE_LONG → chainMktOiLong c₁ mktKey = 0) ∧
      (chainPflLegSide c₁ pKey slotIdx ≠ SIDE_LONG → chainMktOiShort c₁ mktKey = 0) ∧
      chainPflTotalCap c₁ pKey - (chainPflFreeCap c₁ pKey + chainPflLegLockedMm c₁ pKey slotIdx) ≤
        chainPflTotalCap c₂ pKey ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx → chainPflLegBytesEq c₁ c₂ pKey j)
  | .forceClosePair mktKey slotIdx =>
      slotIdx < MAX_LEGS.toNat ∧
      chainPflLegActive c₁ pKey slotIdx = true ∧
      chainPflLegMarket c₁ pKey slotIdx = mktKey ∧
      chainMktStatus c₁ mktKey = STATUS_WINDDOWN ∧
      chainMktWindDownSlot c₁ mktKey + chainMktExitWindow c₁ mktKey ≤ c₁.slot.toNat ∧
      chainPflTotalCap c₁ pKey - (chainPflFreeCap c₁ pKey + chainPflLegLockedMm c₁ pKey slotIdx) ≤
        chainPflTotalCap c₂ pKey ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx → chainPflLegBytesEq c₁ c₂ pKey j)
  | .claimResolved mktKey slotIdx payout =>
      slotIdx < MAX_LEGS.toNat ∧
      chainPflLegActive c₁ pKey slotIdx = true ∧
      chainPflLegMarket c₁ pKey slotIdx = mktKey ∧
      chainMktStatus c₁ mktKey = STATUS_RESOLVED ∧
      payout = (if chainMktResolvedDen c₁ mktKey = 0 then 0
                else (chainPflLegPosPnl c₁ pKey slotIdx * chainMktResolvedNum c₁ mktKey) /
                  chainMktResolvedDen c₁ mktKey) ∧
      chainPflTotalCap c₂ pKey = chainPflTotalCap c₁ pKey + payout ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx → chainPflLegBytesEq c₁ c₂ pKey j)
  | .closedFlat =>
      u ∈ signers ∧
      chainPflTotalCap c₁ pKey = 0 ∧
      chainPflTotalCap c₂ pKey = 0

theorem boundedEventValid_noop_cap_eq {df : DeploymentFacts} {u pKey : Pubkey}
    {signers : List Pubkey} {c₁ c₂ : Chain}
    (h : BoundedEventValid df u pKey signers c₁ c₂ .noop) :
    chainPflTotalCap c₂ pKey = chainPflTotalCap c₁ pKey :=
  h.elim chainPflTotalCap_of_data_eq' (fun h2 => h2.2.1)

theorem boundedEventValid_noop_legs_eq {df : DeploymentFacts} {u pKey : Pubkey}
    {signers : List Pubkey} {c₁ c₂ : Chain}
    (h : BoundedEventValid df u pKey signers c₁ c₂ .noop) :
    chainPflAllLegsBytesEq c₁ c₂ pKey :=
  h.elim chainPflAllLegsBytesEq_of_data_eq (fun h2 => h2.2.2)

theorem boundedEventValid_noop_nonsigning_data_eq {df : DeploymentFacts} {u pKey : Pubkey}
    {signers : List Pubkey} {c₁ c₂ : Chain}
    (hNotSig : u ∉ signers)
    (h : BoundedEventValid df u pKey signers c₁ c₂ .noop) :
    (c₂.acctOrEmpty pKey).data = (c₁.acctOrEmpty pKey).data :=
  h.elim id (fun h2 => absurd h2.1 hNotSig)

/-- Authorization filter parameterized by whether `u` may sign transactions (`userCanSign`).
    When `userCanSign = false`, `.withdraw`, `.signedTrade`, `.matcherTrade true _ _`, and
    `.closedFlat` are strictly forbidden across the entire trace! -/
def BoundedEventAllowedFor (userCanSign : Bool) : BoundedStepEvent → Prop
  | .noop => True
  | .deposit amt => 0 < amt
  | .withdraw amt => userCanSign = true ∧ 0 < amt
  | .refreshLeg _ _ => True
  | .signedTrade _ => userCanSign = true
  | .matcherTrade isTaker _ _ => isTaker = false ∨ userCanSign = true
  | .liquidation _ _ _ => True
  | .clearDeadLeg _ _ => True
  | .forceClosePair _ _ => True
  | .claimResolved _ _ _ => True
  | .closedFlat => userCanSign = true

theorem boundedEventValid_to_allowed {df : DeploymentFacts} {u pKey : Pubkey}
    {signers : List Pubkey} {c₁ c₂ : Chain} {userCanSign : Bool}
    (hNS : userCanSign = false → u ∉ signers) {ev : BoundedStepEvent}
    (hValid : BoundedEventValid df u pKey signers c₁ c₂ ev) :
    BoundedEventAllowedFor userCanSign ev := by
  cases ev with
  | noop => trivial
  | deposit _ => exact hValid.1
  | withdraw _ =>
    cases userCanSign
    · exact absurd hValid.1 (hNS rfl)
    · exact ⟨rfl, hValid.2.1⟩
  | refreshLeg _ _ => trivial
  | signedTrade _ =>
    cases userCanSign
    · exact absurd hValid.1 (hNS rfl)
    · rfl
  | matcherTrade _ _ _ =>
    rcases hValid.1 with ⟨_, hSig⟩ | ⟨hF, _, _⟩
    · cases userCanSign
      · exact absurd hSig (hNS rfl)
      · exact Or.inr rfl
    · exact Or.inl hF
  | liquidation _ _ _ => trivial
  | clearDeadLeg _ _ => trivial
  | forceClosePair _ _ => trivial
  | claimResolved _ _ _ => trivial
  | closedFlat =>
    cases userCanSign
    · exact absurd hValid.1 (hNS rfl)
    · rfl

/-- Single trace step entry recording pre/post `Chain`, tx `signers`, and concrete `BoundedStepEvent`. -/
structure BoundedTraceEntry where
  cPre    : Chain
  cPost   : Chain
  signers : List Pubkey
  ev      : BoundedStepEvent

/-- Exact signed collateral delta of a single trace entry. -/
def entryCapDelta (pKey : Pubkey) (e : BoundedTraceEntry) : Int :=
  (chainPflTotalCap e.cPost pKey : Int) - (chainPflTotalCap e.cPre pKey : Int)

/-- Exact signed net collateral delta over a list of `BoundedTraceEntry` records. -/
def traceNetDelta (pKey : Pubkey) (es : List BoundedTraceEntry) : Int :=
  es.foldr (fun e acc => entryCapDelta pKey e + acc) 0

theorem traceNetDelta_nil (pKey : Pubkey) : traceNetDelta pKey [] = 0 := rfl

theorem traceNetDelta_cons (pKey : Pubkey) (e : BoundedTraceEntry) (es : List BoundedTraceEntry) :
    traceNetDelta pKey (e :: es) = entryCapDelta pKey e + traceNetDelta pKey es := rfl

theorem traceNetDelta_append (pKey : Pubkey) (es₁ es₂ : List BoundedTraceEntry) :
    traceNetDelta pKey (es₁ ++ es₂) = traceNetDelta pKey es₁ + traceNetDelta pKey es₂ := by
  induction es₁ with
  | nil => simp [traceNetDelta]
  | cons e rest ih => simp only [List.cons_append, traceNetDelta_cons, ih]; omega

/-- Inductive contiguous chain of verified `BoundedTraceEntry` steps from `c₀` to `cₙ`.
    Every single step carries BOTH `BoundedEventValid` AND `BoundedEventAllowedFor userCanSign`! -/
inductive BoundedLedgerChain (df : DeploymentFacts) (u pKey : Pubkey) (userCanSign : Bool) :
    Chain → Chain → List BoundedTraceEntry → Prop where
  | nil (c : Chain) : BoundedLedgerChain df u pKey userCanSign c c []
  | cons {c₁ c₂ c₃ : Chain} {signers : List Pubkey} {ev : BoundedStepEvent}
      {rest : List BoundedTraceEntry}
      (hValid : BoundedEventValid df u pKey signers c₁ c₂ ev)
      (hAllow : BoundedEventAllowedFor userCanSign ev)
      (hRest : BoundedLedgerChain df u pKey userCanSign c₂ c₃ rest) :
      BoundedLedgerChain df u pKey userCanSign c₁ c₃ (⟨c₁, c₂, signers, ev⟩ :: rest)

theorem boundedLedgerChain_append {df : DeploymentFacts} {u pKey : Pubkey} {userCanSign : Bool}
    {c₁ c₂ c₃ : Chain} {es₁ es₂ : List BoundedTraceEntry}
    (h₁ : BoundedLedgerChain df u pKey userCanSign c₁ c₂ es₁)
    (h₂ : BoundedLedgerChain df u pKey userCanSign c₂ c₃ es₂) :
    BoundedLedgerChain df u pKey userCanSign c₁ c₃ (es₁ ++ es₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hV hA _ ih => exact .cons hV hA (ih h₂)

theorem boundedLedgerChain_snoc {df : DeploymentFacts} {u pKey : Pubkey} {userCanSign : Bool}
    {c₀ c₁ c₂ : Chain} {signers : List Pubkey} {ev : BoundedStepEvent} {es : List BoundedTraceEntry}
    (hPre : BoundedLedgerChain df u pKey userCanSign c₀ c₁ es)
    (hV : BoundedEventValid df u pKey signers c₁ c₂ ev)
    (hA : BoundedEventAllowedFor userCanSign ev) :
    BoundedLedgerChain df u pKey userCanSign c₀ c₂ (es ++ [⟨c₁, c₂, signers, ev⟩]) :=
  boundedLedgerChain_append hPre (.cons hV hA (.nil c₂))

theorem boundedLedgerChain_telescopes {df : DeploymentFacts} {u pKey : Pubkey} {userCanSign : Bool}
    {c₀ cₙ : Chain} {es : List BoundedTraceEntry}
    (h : BoundedLedgerChain df u pKey userCanSign c₀ cₙ es) :
    (chainPflTotalCap cₙ pKey : Int) - (chainPflTotalCap c₀ pKey : Int) = traceNetDelta pKey es := by
  induction h with
  | nil _ => simp [traceNetDelta]
  | cons _ _ _ ih => simp only [traceNetDelta_cons, entryCapDelta, ← ih]; omega

theorem boundedLedgerChain_entries_valid {df : DeploymentFacts} {u pKey : Pubkey} {userCanSign : Bool}
    {c₀ cₙ : Chain} {es : List BoundedTraceEntry}
    (h : BoundedLedgerChain df u pKey userCanSign c₀ cₙ es) :
    ∀ e ∈ es, BoundedEventValid df u pKey e.signers e.cPre e.cPost e.ev ∧
      BoundedEventAllowedFor userCanSign e.ev := by
  induction h with
  | nil _ => intro _ he; cases he
  | cons hV hA _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨hV, hA⟩
    · exact ih e hmem

/-! ===========================================================================
    SECTION 2: COMPILED HEADER+LEG FRAME (`cfs_*_hl`) & EXACT LOCKED-MM
               FIREWALL CONSERVATION (`L' + T = L + T'`)
    =========================================================================== -/

private theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {b : β} (h : (m >>= f) s = .ok b s') :
    ∃ a sm, m s = .ok a sm ∧ f a sm = .ok b s' :=
  (bind_ok_iff m f b s s').mp h

private theorem legPtrAt_toNat {fData sl : UInt64}
    (hPHi : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSl : sl.toNat < MAX_LEGS.toNat) :
    (Program.legPtrAt fData sl).toNat = fData.toNat + 144 + sl.toNat * 104 := by
  unfold Program.legPtrAt
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hm : (sl * PflOff.legStride).toNat = sl.toNat * 104 := by
    rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
  have ha1 := u64_add_toNat_noWrap (a := fData) (b := PflOff.headerSize) (by omega)
  have ha2 := u64_add_toNat_noWrap (a := fData + PflOff.headerSize) (b := sl * PflOff.legStride) (by omega)
  omega

/-- Any byte in leg `j ≠ slotIdx` is strictly outside `[fData, fData + 144)` AND strictly outside leg `slotIdx`. -/
private theorem other_leg_not_in_hdr_or_leg {fData slotIdx : UInt64}
    (hPHi : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    {j off : Nat} (hj : j < MAX_LEGS.toNat) (hne : j ≠ slotIdx.toNat) (hoff : off < PflOff.legStride.toNat) :
    let x := Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off
    ¬ inSpanNat fData PflOff.headerSize.toNat x ∧
    ¬ inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x ∧
    inSpanNat fData PflOff.size.toNat x := by
  have hM : MAX_LEGS.toNat = 8 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl
  have hS : PflOff.legStride.toNat = 104 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hjN : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLj := legPtrAt_toNat hPHi (sl := UInt64.ofNat j) (by rw [hjN]; omega)
  rw [hjN] at hLj
  have hLs := legPtrAt_toNat hPHi hSl
  have hx := u64_add_ofNat_toNat_noWrap (a := Program.legPtrAt fData (UInt64.ofNat j)) (k := off) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold inSpanNat; rw [hx, hLj]; omega
  · unfold inSpanNat; rw [hx, hLj, hLs]
    intro ⟨h1, h2⟩
    by_cases hlt : j < slotIdx.toNat <;> omega
  · unfold inSpanNat; rw [hx, hLj]; omega

private theorem cfs_freeLegIfEmpty_hl {R : UInt64 → Prop} {pflData slotIdx : Ptr}
    (hNW : pflData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hHdr : ∀ x, inSpanNat pflData PflOff.headerSize.toNat x → R x)
    (hLeg : ∀ x, inSpanNat (Program.legPtrAt pflData slotIdx) PflOff.legStride.toNat x → R x) :
    CpiFreeSpec R 0 (Program.freeLegIfEmpty pflData slotIdx) := by
  have hLb := legPtrAt_toNat hNW hIdx
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hHdrNW : pflData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by omega
  have hLegNW : (Program.legPtrAt pflData slotIdx).toNat + PflOff.legStride.toNat < 2 ^ 64 := by omega
  unfold Program.freeLegIfEmpty
  exact cfs_have (cfs_bind0 (cfs_loadU8 _ _) fun _ =>
    cfs_ite (fun _ =>
      cfs_bind0 (cfs_loadU8 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_ite (fun _ =>
        cfs_bind0 (cfs_zeroWordsLoop_in hLegNW hLeg 13 0 (PflOff.legStride >>> 3) (by decide) (by decide)) fun _ =>
        cfs_bind0 (cfs_loadU8 pflData _) fun _ =>
        cfs_have (cfs_storeU8_in (sz := PflOff.headerSize.toNat) hHdrNW (by decide) hHdr)) fun _ => cfs_pure ())
      fun _ => cfs_pure ())

private theorem cfs_syncLegMargins_hl {R : UInt64 → Prop} {mData pflData slotIdx curSlot : Ptr}
    (hNW : pflData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hHdr : ∀ x, inSpanNat pflData PflOff.headerSize.toNat x → R x)
    (hLeg : ∀ x, inSpanNat (Program.legPtrAt pflData slotIdx) PflOff.legStride.toNat x → R x) :
    CpiFreeSpec R 40 (Program.syncLegMargins mData pflData slotIdx curSlot) := by
  have hLb := legPtrAt_toNat hNW hIdx
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hHdrNW : pflData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by omega
  have hLegNW : (Program.legPtrAt pflData slotIdx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by omega
  unfold Program.syncLegMargins
  refine cfs_have (cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
    cfs_bind_le (d1 := 8) (d2 := 32) (by omega) (cfs_legEffectiveQty mData _) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_bind_le (d1 := 16) (d2 := 16) (by omega) (cfs_computeMarginWithFloor _ _ _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_bind_r0 (cfs_computeMarginWithFloor _ _ _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 pflData _) fun _ => cfs_bind0 (cfs_loadU64 pflData _) fun _ =>
    cfs_have (cfs_have (cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.headerSize.toNat) hHdrNW (by decide) hHdr) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.headerSize.toNat) hHdrNW (by decide) hHdr) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLeg) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLeg) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLeg) fun _ =>
    cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLeg) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_have (cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLeg) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ =>
    cfs_ite (fun _ =>
      cfs_have (cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLeg) fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := PflOff.headerSize.toNat) hHdrNW (by decide) hHdr) fun _ =>
      cfs_addU64At_in (sz := PflOff.headerSize.toNat) hHdrNW (by decide) hHdr))
      fun _ => cfs_ite (fun _ =>
        cfs_have (cfs_bind0 (cfs_loadU64 pflData _) fun _ =>
        cfs_have (cfs_ite (fun _ =>
          cfs_bind0 (cfs_storeU64_in (sz := PflOff.headerSize.toNat) hHdrNW (by decide) hHdr) fun _ =>
          cfs_bind0 (cfs_addU64At_in (sz := PflOff.headerSize.toNat) hHdrNW (by decide) hHdr) fun _ =>
          cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLeg)
          fun _ => cfs_pure ())))
        fun _ => cfs_pure ()))))

private theorem cfs_addU64At_exact {base off delta : UInt64} (hNW : base.toNat + off.toNat + 8 < 2 ^ 64) :
    CpiFreeSpec (fun x => inSpanNat (base + off) 8 x) 0 (Program.addU64At base off delta) := by
  have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  have h1 := cfs_addU64At_in (R := fun _ => True) (base := base) (off := off) (delta := delta)
    (sz := off.toNat + 8) (by omega) (Nat.le_refl _) (fun _ _ => trivial)
  refine ⟨h1.1, fun s _ s' _ _ hOk => ?_⟩
  have ⟨_, hs'⟩ := UserSecurity.addU64At_ok_pure hOk
  refine ⟨by rw [hs']; rfl, by rw [hs']; rfl, by rw [hs']; exact Nat.le_refl _, by rw [hs']; exact Nat.le_refl _,
    fun x _ hNot => by
      rw [hs']
      exact UserSecurity.mem_writeU64_outside_pure s (base + off) x _ (by rw [hbo]; omega) fun ⟨h1', h2'⟩ =>
        hNot ⟨h1', h2'⟩⟩

private theorem cfs_creditMarketFromLoser_248 {R : UInt64 → Prop} {dData mData capDeb : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 248 ≤ 2 ^ 64)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 248 x → R x) :
    CpiFreeSpec R 0 (Program.creditMarketFromLoser dData mData capDeb) := by
  unfold Program.creditMarketFromLoser
  exact cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
    cfs_have (cfs_ite (fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := 248) hMNW (by decide) hMkt) fun _ =>
      cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ => cfs_pure ())) fun _ hjp =>
    cfs_ite (fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := 248) hMNW (by decide) hMkt) fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := 248) hMNW (by decide) hMkt) fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) hjp) fun _ => hjp ())

private theorem cfs_writeOffShortfall_248 {R : UInt64 → Prop} {mData sf : Ptr} (allowBankrupt : Bool)
    (hMNW : mData.toNat + 248 ≤ 2 ^ 64) (hMkt : ∀ x, inSpanNat mData 248 x → R x) :
    CpiFreeSpec R 0 (Program.writeOffShortfall mData sf allowBankrupt) := by
  unfold Program.writeOffShortfall
  exact cfs_ite (fun _ => cfs_pure 0) fun _ => cfs_ite (fun _ => cfs_fail _) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
      cfs_have (cfs_jp1 (d2 := 0) (fun _ => cfs_pure _) fun _ hjp2 =>
        cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in (sz := 248) hMNW (by decide) hMkt) hjp2) fun _ => hjp2 ())) fun _ hjp1 =>
      cfs_ite (fun _ => cfs_bind0 (cfs_subU64At_in (sz := 248) hMNW (by decide) hMkt) hjp1) fun _ => hjp1 ())

private theorem cfs_creditSatGain_248 {R : UInt64 → Prop} {mData posPnl rawGain : Ptr}
    (hMNW : mData.toNat + 248 ≤ 2 ^ 64) (hMkt : ∀ x, inSpanNat mData 248 x → R x) :
    CpiFreeSpec R 0 (Program.creditSatGain mData posPnl rawGain) := by
  unfold Program.creditSatGain
  exact cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_have (
    cfs_bind0 (cfs_storeU64_in (sz := 248) hMNW (by decide) hMkt) fun _ => cfs_pure _)

private theorem cfs_realizeFrontedPnl_cap {R : UInt64 → Prop} {dData mData fData posPnl rPool totPnl availIns : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 248 ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.headerSize.toNat < 2 ^ 64)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 248 x → R x)
    (hCap : ∀ x, inSpanNat (fData + PflOff.capital) 8 x → R x) :
    CpiFreeSpec R 0 (Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns) := by
  have hAddCap : CpiFreeSpec R 0 (Program.addU64At fData PflOff.capital posPnl) :=
    (cfs_addU64At_exact (by have : PflOff.capital.toNat = 88 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)).mono hCap (Nat.le_refl _)
  unfold Program.realizeFrontedPnl
  refine cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_ite (fun _ => ?_) (fun _ => cfs_pure posPnl)
  exact cfs_have (cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
    cfs_jp1 (d2 := 0) (fun _ =>
      cfs_bind0 hAddCap fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := 248) hMNW (by decide) hMkt) fun _ => cfs_pure 0) fun _ hjp2 =>
    cfs_ite (fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := 248) hMNW (by decide) hMkt) fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := 248) hMNW (by decide) hMkt) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
    cfs_ite (fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := 248) hMNW (by decide) hMkt) fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) hjp1) fun _ => hjp1 ()))

private theorem cfs_realizeWinnerPnl_cap {R : UInt64 → Prop} {dData mData fData posPnl curSlot : Ptr} (forceHaircut : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 248 ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.headerSize.toNat < 2 ^ 64)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 248 x → R x)
    (hCap : ∀ x, inSpanNat (fData + PflOff.capital) 8 x → R x) :
    CpiFreeSpec R 8 (Program.realizeWinnerPnl dData mData fData posPnl curSlot forceHaircut) := by
  have hAddCap : ∀ p : UInt64, CpiFreeSpec R 0 (Program.addU64At fData PflOff.capital p) := fun p =>
    (cfs_addU64At_exact (by have : PflOff.capital.toNat = 88 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)).mono hCap (Nat.le_refl _)
  unfold Program.realizeWinnerPnl
  refine cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_bind0 (cfs_loadU8 mData _) fun _ => cfs_ite (fun _ => ?_) (fun _ => ?_)
  · refine cfs_bind0 (cfs_loadU64 mData _) fun _ =>
      cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_have (
      cfs_ite (fun _ => cfs_le (by omega) (cfs_pure posPnl)) fun _ =>
        cfs_bind_r0 (cfs_haircutPayoutU64 _ _ _) fun _ =>
        cfs_jp1 (d2 := 0) (fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := 248) hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_loadU64 mData _) fun _ =>
          cfs_jp1 (d2 := 0) (fun _ => cfs_pure 0) fun _ hjp2 =>
            cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in (sz := 248) hMNW (by decide) hMkt) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := 248) hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
          cfs_bind0 (hAddCap _) fun _ =>
          cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) hjp1) fun _ => hjp1 ())
  · refine cfs_ite (fun _ => ?_) (fun _ => ?_)
    · exact cfs_bind_r0 (cfs_haircutPayoutU64 _ _ _) fun _ =>
        cfs_jp1 (d2 := 0) (fun _ => cfs_bind0 (cfs_subU64At_in (sz := 248) hMNW (by decide) hMkt) fun _ => cfs_pure 0) fun _ hjp1 =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := 248) hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
          cfs_bind0 (hAddCap _) fun _ =>
          cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) hjp1) fun _ => hjp1 ()
    · exact cfs_bind0 (cfs_loadU16 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
        cfs_have (cfs_bind0 (cfs_loadU8 mData _) fun _ =>
        cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
          cfs_bind0 (cfs_checkedAdd64 _ _) fun _ =>
          cfs_jp1 (d2 := 0) (fun _ => cfs_have (cfs_realizeFrontedPnl_cap hDNW hMNW hPNW hDex hMkt hCap)) fun _ hjp =>
          cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure _) hjp)) fun _ =>
            cfs_bind_r0 (cfs_mulDiv64 _ _ _) hjp)
          fun _ => cfs_le (by omega) (cfs_pure posPnl))

private theorem cfs_settleFirewallLoss_hl {R : UInt64 → Prop} {dData mData fData slotIdx posPnl loss : Ptr}
    (allowBankrupt : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 248 ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 248 x → R x)
    (hHdr : ∀ x, inSpanNat fData PflOff.headerSize.toNat x → R x)
    (hLeg : ∀ x, inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x → R x) :
    CpiFreeSpec R 0 (Program.settleFirewallLoss dData mData fData (Program.legPtrAt fData slotIdx) posPnl loss allowBankrupt) := by
  have hLb := legPtrAt_toNat hPNW hIdx
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hHdrNW : fData.toNat + PflOff.headerSize.toNat < 2 ^ 64 := by omega
  have hLegNW : (Program.legPtrAt fData slotIdx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by omega
  unfold Program.settleFirewallLoss
  exact cfs_have (cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
    cfs_have (cfs_bind0 (cfs_loadU64 fData _) fun _ =>
    cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
      cfs_have (cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
        cfs_bind0 (cfs_writeOffShortfall_248 allowBankrupt hMNW hMkt) fun _ =>
        cfs_have (cfs_jp1 (d2 := 0) (fun _ => cfs_pure _) fun _ hjp4 =>
          cfs_ite (fun _ =>
            cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
            cfs_bind0 (cfs_creditMarketFromLoser_248 hDNW hMNW hDex hMkt) hjp4) fun _ => hjp4 ())) fun _ hjp3 =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLeg) fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := PflOff.headerSize.toNat) (Nat.le_of_lt hHdrNW) (by decide) hHdr) hjp3) fun _ => hjp3 ()))) fun _ hjp2 =>
      cfs_ite (fun _ =>
        cfs_bind0 (cfs_storeU64_in (sz := PflOff.headerSize.toNat) (Nat.le_of_lt hHdrNW) (by decide) hHdr) hjp2) fun _ => hjp2 ()))) fun _ hjp1 =>
    cfs_ite (fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := 248) hMNW (by decide) hMkt) hjp1) fun _ => hjp1 ()))

private theorem cfs_settleAndRefreshLeg_hl {R : UInt64 → Prop} {dData mData fData slotIdx curSlot : Ptr}
    (forceHaircut allowBankrupt : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 248 ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 248 x → R x)
    (hHdr : ∀ x, inSpanNat fData PflOff.headerSize.toNat x → R x)
    (hLeg : ∀ x, inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x → R x) :
    CpiFreeSpec R 56 (Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut allowBankrupt) := by
  have hLb := legPtrAt_toNat hPNW hIdx
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hHdrNW : fData.toNat + PflOff.headerSize.toNat < 2 ^ 64 := by omega
  have hLegNW : (Program.legPtrAt fData slotIdx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by omega
  have hCapR : ∀ x, inSpanNat (fData + PflOff.capital) 8 x → R x := fun x hx => by
    apply hHdr x; unfold inSpanNat at hx ⊢
    have h88 := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by have : PflOff.capital.toNat = 88 := rfl; omega)
    rw [h88] at hx; have : PflOff.capital.toNat = 88 := rfl; omega
  unfold Program.settleAndRefreshLeg
  apply cfs_have
  apply cfs_bind0 (cfs_loadU8 _ _); intro side
  apply cfs_bind0 (cfs_loadU64 _ _); intro rawB
  apply cfs_bind0 (cfs_loadU64 _ _); intro posPnl0
  have hTail : ∀ (p sf : UInt64), CpiFreeSpec R 48 (do
      let __x ← Program.realizeWinnerPnl dData mData fData p curSlot forceHaircut
      have posPnl : UInt64 := __x
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl posPnl
      Program.syncLegMargins mData fData slotIdx curSlot
      pure sf) := fun p sf => by
    apply cfs_bind_le (d1 := 8) (d2 := 40) (by omega)
      (cfs_realizeWinnerPnl_cap forceHaircut hDNW hMNW hHdrNW hDex hMkt hCapR)
    intro p'
    apply cfs_have
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLeg); intro _
    apply cfs_bind_r0 (cfs_syncLegMargins_hl hPNW hIdx hHdr hLeg); intro _
    exact cfs_pure sf
  apply cfs_have
  apply cfs_ite
  · intro _
    apply cfs_bind0 (cfs_loadU64 mData _); intro kSide
    apply cfs_bind0 (cfs_loadU64 _ _); intro entryK
    have hInner : ∀ (p sf : UInt64), CpiFreeSpec R 48 (do
        let __r ← storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK kSide
        (fun __r posPnl shortfall => do
          let __x ← Program.realizeWinnerPnl dData mData fData posPnl curSlot forceHaircut
          have posPnl : UInt64 := __x
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl posPnl
          Program.syncLegMargins mData fData slotIdx curSlot
          pure shortfall) __r p sf) := fun p sf => by
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLeg); intro _
      exact hTail p sf
    apply cfs_have
    apply cfs_ite
    · intro _
      apply cfs_bind_le (d1 := 8) (d2 := 48) (by omega) (cfs_mulDiv64Sat _ _ _); intro _
      apply cfs_bind0 (cfs_creditSatGain_248 hMNW hMkt); intro p'
      apply cfs_have
      exact hInner p' 0
    · intro _
      apply cfs_ite
      · intro _
        apply cfs_bind_le (d1 := 8) (d2 := 48) (by omega) (cfs_mulDiv64CeilSat _ _ _); intro _
        apply cfs_bind0 (cfs_loadU64 mData _); intro _
        apply cfs_bind0 (cfs_settleFirewallLoss_hl allowBankrupt hDNW hMNW hPNW hIdx hDex hMkt hHdr hLeg); intro pr
        apply cfs_bind0 (cfs_loadU64 mData _); intro _
        apply cfs_have
        apply cfs_ite
        · intro _
          apply cfs_bind0 (cfs_storeU64_in (base := mData) (off := MktOff.lastRampSlot) (sz := 248) hMNW (by decide) hMkt); intro _
          apply cfs_have; apply cfs_have; exact hInner pr.1 pr.2
        · intro _
          apply cfs_have; apply cfs_have; exact hInner pr.1 pr.2
      · intro _; exact cfs_le (by omega) (hInner posPnl0 0)
  · intro _; exact cfs_le (by omega) (hTail posPnl0 0)

/-! ### Exact Locked-MM Balance (`L' + T = L + T'`) Across Core Settlement Primitives -/

private theorem lock_balance_trans {L₀ T₀ L₁ T₁ L₂ T₂ : Nat}
    (h1 : L₁ + T₀ = L₀ + T₁) (h2 : L₂ + T₁ = L₁ + T₂) :
    L₂ + T₀ = L₀ + T₂ := by omega

private theorem firewall_of_lock_balance {F₀ T₀ L₀ F₁ T₁ L₁ : Nat}
    (h : L₁ + T₀ = L₀ + T₁) :
    (F₀ + T₀) - (F₀ + L₀) ≤ F₁ + T₁ := by omega

private theorem freeLegIfEmpty_lock_balance {fData slotIdx : UInt64} {s s' : SvmState}
    (hPHi : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (h : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
      (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
    (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat := by
  have hLb := legPtrAt_toNat hPHi hSl
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hS : PflOff.legStride.toNat = 104 := rfl
  have h16 := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
  have h96 := u64_add_toNat_noWrap (a := Program.legPtrAt fData slotIdx) (b := LegOff.lockedMm) (by have : LegOff.lockedMm.toNat = 96 := rfl; omega)
  have h4 := u64_add_toNat_noWrap (a := fData) (b := PflOff.legCount) (by have : PflOff.legCount.toNat = 4 := rfl; omega)
  unfold Program.freeLegIfEmpty at h
  obtain ⟨act, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := UserSecurity.loadU8_ok_pure h1; subst s1
  by_cases hAct : (act != 0) = true
  · simp only [hAct, ↓reduceIte] at k1
    obtain ⟨side, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
    obtain ⟨rawB, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := UserSecurity.loadU64_ok_pure h3; subst s3
    obtain ⟨pnl, s4, h4', k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := UserSecurity.loadU64_ok_pure h4'; subst s4
    obtain ⟨lock, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hLk, hs5⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
    by_cases hFl : (side == SIDE_FLAT && rawB == 0 && pnl == 0 && lock == 0) = true
    · simp only [hFl, ↓reduceIte] at k5
      have hLk0 : lock = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hFl).2
      obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5
      obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := UserSecurity.loadU8_ok_pure h7; subst s7
      have hs' := UserSecurity.storeU8_ok_pure k7
      have hW : (PflOff.legStride >>> 3).toNat * 8 = 104 := by decide
      have hZOk := UserSecurity.zeroWordsLoop_ok_pure (by have : (0 : UInt64).toNat = 0 := rfl; rw [hW]; omega) h6
      have hTLkEq : s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (by rw [h16]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) fun x hx => by
          unfold inSpan at hx; rw [h16] at hx
          have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.legCount.toNat = 4 := rfl; have : (8 : UInt64).toNat = 8 := rfl
          rw [hs', UserSecurity.mem_writeU8_other s6 _ x _ (fun heq => by rw [heq, h4] at hx; omega),
              hZOk.2.2.2.1 x (fun ⟨ha, _⟩ => by have : (0 : UInt64).toNat = 0 := rfl; omega)]
      have hLkPost0 : s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = 0 := by
        have hEq0 : s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) =
            SvmState.readU64 { s' with mem := fun _ => 0 } (Program.legPtrAt fData slotIdx + LegOff.lockedMm) :=
          readU64_eq_of_memEqRange (by rw [h96]; have : LegOff.lockedMm.toNat = 96 := rfl; omega) fun x hx => by
            unfold inSpan at hx; rw [h96] at hx
            have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.legCount.toNat = 4 := rfl; have : (8 : UInt64).toNat = 8 := rfl
            rw [hs', UserSecurity.mem_writeU8_other s6 _ x _ (fun heq => by rw [heq, h4] at hx; omega)]
            exact hZOk.2.2.2.2 x (by have : (0 : UInt64).toNat = 0 := rfl; omega) (by have : (0 : UInt64).toNat = 0 := rfl; rw [hW]; omega)
        rw [hEq0]; unfold SvmState.readU64 SvmState.readU32; dsimp only; rfl
      rw [hTLkEq, hLkPost0, ← hLk, hLk0]
    · simp only [hFl, Bool.false_eq_true, ↓reduceIte] at k5; cases k5; rfl
  · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at k1; cases k1; rfl

private theorem ite_true_exec {p : Prop} [Decidable p] {α : Type} {a b : SvmState → α}
    {s : SvmState} {r : α} (hp : p) (h : (if p then a else b) s = r) : a s = r := by
  rw [ite_eq_left_iff.mpr (fun hn => absurd hp hn)] at h; exact h

private theorem ite_false_exec {p : Prop} [Decidable p] {α : Type} {a b : SvmState → α}
    {s : SvmState} {r : α} (hp : ¬ p) (h : (if p then a else b) s = r) : b s = r := by
  rw [ite_eq_right_iff.mpr (fun ht => absurd ht hp)] at h; exact h

private theorem syncLegMargins_rebal_lock_balance {fData slotIdx nMm oldLock : UInt64} {s21 s' : SvmState}
    (hPHi : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (hOL : oldLock = s21.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm))
    (k22 : (if oldLock > nMm then do
              let rel := oldLock - nMm
              storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm nMm
              Program.subU64At fData PflOff.totalLockedMm rel
              Program.addU64At fData PflOff.capital rel
            else if nMm > oldLock then do
              let need := nMm - oldLock
              let freeCap ← loadU64 fData PflOff.capital
              let topUp := if need < freeCap then need else freeCap
              if topUp > 0 then do
                storeU64 fData PflOff.capital (freeCap - topUp)
                Program.addU64At fData PflOff.totalLockedMm topUp
                storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (oldLock + topUp)
            else pure ()) s21 = .ok () s') :
    (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
      (s21.readU64 (fData + PflOff.totalLockedMm)).toNat =
    (s21.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat := by
  have hLb := legPtrAt_toNat hPHi hSl
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have h16 := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
  have h88 := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by have : PflOff.capital.toNat = 88 := rfl; omega)
  have h96 := u64_add_toNat_noWrap (a := Program.legPtrAt fData slotIdx) (b := LegOff.lockedMm) (by have : LegOff.lockedMm.toNat = 96 := rfl; omega)
  have hTLk16 : PflOff.totalLockedMm.toNat = 16 := rfl
  have hCap88 : PflOff.capital.toNat = 88 := rfl
  have hL96 : LegOff.lockedMm.toNat = 96 := rfl
  by_cases hGt1 : oldLock > nMm
  · replace k22 := ite_true_exec hGt1 k22
    obtain ⟨_, t1, ht1, kt1⟩ := bind_ok_elim k22; have hst1 := UserSecurity.storeU64_ok_pure ht1
    obtain ⟨_, t2, ht2, kt2⟩ := bind_ok_elim kt1; have ⟨hleT, hst2⟩ := UserSecurity.subU64At_ok_pure ht2
    have ⟨_, hst3⟩ := UserSecurity.addU64At_ok_pure kt2
    have hGtN : nMm.toNat < oldLock.toNat := UInt64.lt_iff_toNat_lt.mp hGt1
    have hRelN : (oldLock - nMm).toNat = oldLock.toNat - nMm.toNat :=
      UserSecurity.u64_sub_toNat_noWrap' oldLock nMm (Nat.le_of_lt hGtN)
    have hT1Eq : t1.readU64 (fData + PflOff.totalLockedMm) = s21.readU64 (fData + PflOff.totalLockedMm) := by
      rw [hst1]; exact UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega))
    have hLPost : s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = nMm := by
      rw [hst3, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
          hst2, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
          hst1, UserSecurity.readU64_writeU64_same_pure]
    have hTPost : (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s21.readU64 (fData + PflOff.totalLockedMm)).toNat - (oldLock - nMm).toNat := by
      rw [hst3, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          hst2, UserSecurity.readU64_writeU64_same_pure, UserSecurity.u64_sub_toNat_noWrap' _ _ hleT, hT1Eq]
    rw [hT1Eq] at hleT
    rw [hLPost, hTPost, ← hOL, hRelN]; omega
  · replace k22 := ite_false_exec hGt1 k22
    by_cases hGt2 : nMm > oldLock
    · replace k22 := ite_true_exec hGt2 k22
      obtain ⟨freeCap, sF, ht1, kt1⟩ := bind_ok_elim k22; have ⟨_, hsF⟩ := UserSecurity.loadU64_ok_pure ht1; subst sF
      let topUp := if nMm - oldLock < freeCap then nMm - oldLock else freeCap
      by_cases htu : topUp > 0
      · replace kt1 := ite_true_exec htu kt1
        obtain ⟨_, t2, ht2, kt2⟩ := bind_ok_elim kt1; have hst2 := UserSecurity.storeU64_ok_pure ht2
        obtain ⟨_, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨hNWt, hst3⟩ := UserSecurity.addU64At_ok_pure ht3
        have hst4 := UserSecurity.storeU64_ok_pure kt3
        have hGtN : oldLock.toNat < nMm.toNat := UInt64.lt_iff_toNat_lt.mp hGt2
        have hTuLe : topUp.toNat ≤ nMm.toNat - oldLock.toNat := by
          dsimp only [topUp]
          by_cases hlt : nMm - oldLock < freeCap
          · simp only [hlt, ↓reduceIte]; rw [UserSecurity.u64_sub_toNat_noWrap' nMm oldLock (Nat.le_of_lt hGtN)]; exact Nat.le_refl _
          · simp only [hlt, ↓reduceIte]
            have hge : freeCap.toNat ≤ (nMm - oldLock).toNat :=
              Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
            rw [UserSecurity.u64_sub_toNat_noWrap' nMm oldLock (Nat.le_of_lt hGtN)] at hge; exact hge
        have hAddLk : (oldLock + topUp).toNat = oldLock.toNat + topUp.toNat :=
          u64_add_toNat_noWrap (by have := nMm.toNat_lt; omega)
        have hT2Eq : t2.readU64 (fData + PflOff.totalLockedMm) = s21.readU64 (fData + PflOff.totalLockedMm) := by
          rw [hst2]; exact UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega))
        have hLPost : s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = oldLock + topUp := by
          rw [hst4]; exact UserSecurity.readU64_writeU64_same_pure _ _ _
        have hTPost : (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
            (s21.readU64 (fData + PflOff.totalLockedMm)).toNat + topUp.toNat := by
          rw [hst4, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
              hst3, UserSecurity.readU64_writeU64_same_pure, u64_add_toNat_noWrap hNWt, hT2Eq]
        rw [hLPost, hAddLk, hTPost, ← hOL]; omega
      · replace kt1 := ite_false_exec htu kt1; cases kt1; rfl
    · replace k22 := ite_false_exec hGt2 k22; cases k22; rfl

private theorem syncLegMargins_lock_balance {mData fData slotIdx curSlot : UInt64} {s s' : SvmState}
    (hPLo : ACC_MEM_LO.toNat ≤ fData.toNat)
    (hPHi : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (hSpLo : 48 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
      (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
    (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat := by
  have hLb := legPtrAt_toNat hPHi hSl
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have h16 := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
  have h96 := u64_add_toNat_noWrap (a := Program.legPtrAt fData slotIdx) (b := LegOff.lockedMm) (by have : LegOff.lockedMm.toNat = 96 := rfl; omega)
  unfold Program.syncLegMargins at h
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, hs2⟩ := UserSecurity.loadU64_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k
  have ⟨_, _, hSp3Le, hSp3Drop, hM3⟩ := (cfs_legEffectiveQty (R := fun _ => False) mData _).2 s _ s3 (by omega) hSpHi h3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, hs4⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, hs5⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, hs6⟩ := UserSecurity.loadU64_ok_pure h6; subst s6
  obtain ⟨nMm, s7, h7, k⟩ := bind_ok_elim k
  have ⟨_, _, hSp7Le, hSp7Drop, hM7⟩ := (cfs_computeMarginWithFloor (R := fun _ => False) _ _ _ _).2 s3 nMm s7 (by omega) (Nat.le_trans hSp3Le hSpHi) h7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, hs8⟩ := UserSecurity.loadU64_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k
  have ⟨_, _, _, _, hM9⟩ := (cfs_computeMarginWithFloor (R := fun _ => False) _ _ _ _).2 s7 _ s9 (by omega) (Nat.le_trans hSp7Le (Nat.le_trans hSp3Le hSpHi)) h9
  have hM09 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s9.mem x = s.mem x := fun x hx =>
    (hM9 x hx id).trans ((hM7 x hx id).trans (hM3 x hx id))
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, hs10⟩ := UserSecurity.loadU64_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, hs11⟩ := UserSecurity.loadU64_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _, _, hs12⟩ := UserSecurity.checkedAdd64_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨_, _, _, hs13⟩ := UserSecurity.checkedAdd64_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have hs14 := UserSecurity.storeU64_ok_pure h14
  obtain ⟨_, s15, h15, k⟩ := bind_ok_elim k; have hs15 := UserSecurity.storeU64_ok_pure h15
  obtain ⟨_, s16, h16', k⟩ := bind_ok_elim k; have hs16 := UserSecurity.storeU64_ok_pure h16'
  obtain ⟨_, s17, h17, k⟩ := bind_ok_elim k; have hs17 := UserSecurity.storeU64_ok_pure h17
  obtain ⟨_, s18, h18, k⟩ := bind_ok_elim k; have hs18 := UserSecurity.storeU64_ok_pure h18
  obtain ⟨_, s19, h19, k⟩ := bind_ok_elim k; have hs19 := UserSecurity.storeU8_ok_pure h19
  obtain ⟨_, s20, h20, k⟩ := bind_ok_elim k; have ⟨_, hs20⟩ := UserSecurity.loadU64_ok_pure h20; subst s20
  obtain ⟨_, s21, h21, k⟩ := bind_ok_elim k; have hs21 := UserSecurity.storeU8_ok_pure h21
  obtain ⟨oldLock, s22, h22, k22⟩ := bind_ok_elim k; have ⟨hOL, hs22⟩ := UserSecurity.loadU64_ok_pure h22; subst s22
  have hS21Mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      (a.toNat < fData.toNat + 96 ∨ (Program.legPtrAt fData slotIdx).toNat + 96 ≤ a.toNat) →
      s21.mem a = s.mem a := fun a ha hOut => by
    have hW64 : ∀ (st : SvmState) (q v : UInt64), q.toNat + 8 < 2 ^ 64 →
        (fData.toNat + 96 ≤ q.toNat ∧ q.toNat + 8 ≤ (Program.legPtrAt fData slotIdx).toNat + 96) →
        (st.writeU64 q v).mem a = st.mem a := fun st q v hnw hq =>
      UserSecurity.mem_writeU64_outside_pure st q a v hnw (fun ⟨h1', h2'⟩ => by rcases hOut with h | h <;> omega)
    have hW8 : ∀ (st : SvmState) (q : UInt64) (v : UInt8),
        (fData.toNat + 96 ≤ q.toNat ∧ q.toNat < (Program.legPtrAt fData slotIdx).toNat + 96) →
        (st.writeU8 q v).mem a = st.mem a := fun st q v hq =>
      UserSecurity.mem_writeU8_other st q a v (fun heq => by rw [heq] at hOut; rcases hOut with h | h <;> omega)
    have h96f : (fData + PflOff.totalMm).toNat = fData.toNat + 96 :=
      u64_add_toNat_noWrap (by have : PflOff.totalMm.toNat = 96 := rfl; omega)
    have h104f : (fData + PflOff.totalIm).toNat = fData.toNat + 104 :=
      u64_add_toNat_noWrap (by have : PflOff.totalIm.toNat = 104 := rfl; omega)
    have h72l : (Program.legPtrAt fData slotIdx + LegOff.cachedMm).toNat = (Program.legPtrAt fData slotIdx).toNat + 72 :=
      u64_add_toNat_noWrap (by have : LegOff.cachedMm.toNat = 72 := rfl; omega)
    have h80l : (Program.legPtrAt fData slotIdx + LegOff.cachedIm).toNat = (Program.legPtrAt fData slotIdx).toNat + 80 :=
      u64_add_toNat_noWrap (by have : LegOff.cachedIm.toNat = 80 := rfl; omega)
    have h88l : (Program.legPtrAt fData slotIdx + LegOff.lastRefreshSlot).toNat = (Program.legPtrAt fData slotIdx).toNat + 88 :=
      u64_add_toNat_noWrap (by have : LegOff.lastRefreshSlot.toNat = 88 := rfl; omega)
    have h2l : (Program.legPtrAt fData slotIdx + LegOff.bankruptMark).toNat = (Program.legPtrAt fData slotIdx).toNat + 2 :=
      u64_add_toNat_noWrap (by have : LegOff.bankruptMark.toNat = 2 := rfl; omega)
    have h3l : (Program.legPtrAt fData slotIdx + LegOff.postOracle).toNat = (Program.legPtrAt fData slotIdx).toNat + 3 :=
      u64_add_toNat_noWrap (by have : LegOff.postOracle.toNat = 3 := rfl; omega)
    rw [hs21, hW8 _ _ _ ⟨by omega, by omega⟩,
        hs19, hW8 _ _ _ ⟨by omega, by omega⟩,
        hs18, hW64 _ _ _ (by omega) ⟨by omega, by omega⟩,
        hs17, hW64 _ _ _ (by omega) ⟨by omega, by omega⟩,
        hs16, hW64 _ _ _ (by omega) ⟨by omega, by omega⟩,
        hs15, hW64 _ _ _ (by omega) ⟨by omega, by omega⟩,
        hs14, hW64 _ _ _ (by omega) ⟨by omega, by omega⟩, hM09 a ha]
  have hT21 : s21.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) fun x hx => by
      unfold inSpan at hx; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl
      exact hS21Mem x (by omega) (Or.inl (by omega))
  have hL21 : s21.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) :=
    readU64_eq_of_memEqRange (by have : LegOff.lockedMm.toNat = 96 := rfl; omega) fun x hx => by
      unfold inSpan at hx; have : LegOff.lockedMm.toNat = 96 := rfl; have : (8 : UInt64).toNat = 8 := rfl
      exact hS21Mem x (by omega) (Or.inr (by omega))
  rw [← hT21, ← hL21]
  exact syncLegMargins_rebal_lock_balance hPHi hSl hOL k22

private theorem settleFirewallLoss_lock_balance {dData mData fData slotIdx posPnl loss : UInt64}
    {allowBankrupt : Bool} {res : UInt64 × UInt64} {s s' : SvmState}
    (hL : UserSecurity.ValidLayout1 dData mData fData)
    (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.settleFirewallLoss dData mData fData (Program.legPtrAt fData slotIdx) posPnl loss allowBankrupt s = .ok res s') :
    (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
      (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
    (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat := by
  have hAccEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  have hLb := legPtrAt_toNat hL.pHi hSl
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have h16 := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; have := hL.pHi; omega)
  have h88 := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by have : PflOff.capital.toNat = 88 := rfl; have := hL.pHi; omega)
  have h96 := u64_add_toNat_noWrap (a := Program.legPtrAt fData slotIdx) (b := LegOff.lockedMm) (by have : LegOff.lockedMm.toNat = 96 := rfl; have := hL.pHi; omega)
  have hTLk16 : PflOff.totalLockedMm.toNat = 16 := rfl; have hCap88 : PflOff.capital.toNat = 88 := rfl; have hL96 : LegOff.lockedMm.toNat = 96 := rfl
  have hNotP : ∀ (p : UInt64), (p = fData + PflOff.totalLockedMm ∨ p = Program.legPtrAt fData slotIdx + LegOff.lockedMm) →
      ∀ x, inSpan p 8 x → ACC_MEM_LO.toNat ≤ x.toNat ∧ ¬ inSpanNat dData DexOff.size.toNat x ∧ ¬ inSpanNat mData 352 x := fun p hp x hx => by
    have hP : p.toNat = fData.toNat + 16 ∨ p.toNat = fData.toNat + 144 + slotIdx.toNat * 104 + 96 := by
      rcases hp with rfl | rfl
      · left; omega
      · right; omega
    unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
    have hDP := hL.dp; have hMP := hL.mp; unfold UserSecurity.spansDisjoint at hDP hMP
    have : MktOff.size.toNat = 416 := rfl; have hPLo := hL.pLo
    refine ⟨by rcases hP with h' | h' <;> omega, fun hin => ?_, fun hin => ?_⟩
    · unfold inSpanNat at hin; rcases hDP with d | d <;> (rcases hP with h' | h' <;> omega)
    · unfold inSpanNat at hin; rcases hMP with d | d <;> (rcases hP with h' | h' <;> omega)
  have hPresOfDM : ∀ (st1 st2 : SvmState),
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData 352 x → st2.mem x = st1.mem x) →
      st2.readU64 (fData + PflOff.totalLockedMm) = st1.readU64 (fData + PflOff.totalLockedMm) ∧
      st2.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = st1.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) :=
    fun st1 st2 hMem =>
      ⟨readU64_eq_of_memEqRange (by have := hL.pHi; omega) fun x hx =>
        let ⟨a, b, c⟩ := hNotP _ (Or.inl rfl) x hx; hMem x a b c,
       readU64_eq_of_memEqRange (by have := hL.pHi; omega) fun x hx =>
        let ⟨a, b, c⟩ := hNotP _ (Or.inr rfl) x hx; hMem x a b c⟩
  -- Peel `if pnlBurned > 0`
  have hStep1 : ∀ (s1 : SvmState),
      s1.stackSp = s.stackSp →
      s1.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) →
      s1.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) →
      (do
        let rem1 := loss - (if loss < posPnl then loss else posPnl)
        let freeCap ← loadU64 fData PflOff.capital
        let freeDeb := if rem1 < freeCap then rem1 else freeCap
        if freeDeb > 0 then storeU64 fData PflOff.capital (freeCap - freeDeb)
        let rem2 := rem1 - freeDeb
        let legLock ← loadU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm
        let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - lockDeb)
          Program.subU64At fData PflOff.totalLockedMm lockDeb
        let sf ← Program.writeOffShortfall mData (rem2 - lockDeb) allowBankrupt
        let capDeb := freeDeb + lockDeb
        if capDeb > 0 then
          Program.subU64At dData DexOff.totalCapital capDeb
          Program.creditMarketFromLoser dData mData capDeb
        return (posPnl - (if loss < posPnl then loss else posPnl), sf)) s1 = .ok res s' →
      (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
        (s'.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    intro s1 hSp1 hT1 hL1 k1
    obtain ⟨freeCap, _, hf, k2⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure hf).2] at k2
    -- Peel `if freeDeb > 0`
    have hStep2 : ∀ (s2 : SvmState),
        s2.stackSp = s.stackSp →
        s2.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) →
        s2.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) →
        (do
          let rem2 := (loss - (if loss < posPnl then loss else posPnl)) -
            (if loss - (if loss < posPnl then loss else posPnl) < freeCap then loss - (if loss < posPnl then loss else posPnl) else freeCap)
          let legLock ← loadU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm
          let lockDeb := if rem2 < legLock then rem2 else legLock
          if lockDeb > 0 then
            storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - lockDeb)
            Program.subU64At fData PflOff.totalLockedMm lockDeb
          let sf ← Program.writeOffShortfall mData (rem2 - lockDeb) allowBankrupt
          let capDeb := (if loss - (if loss < posPnl then loss else posPnl) < freeCap then loss - (if loss < posPnl then loss else posPnl) else freeCap) + lockDeb
          if capDeb > 0 then
            Program.subU64At dData DexOff.totalCapital capDeb
            Program.creditMarketFromLoser dData mData capDeb
          return (posPnl - (if loss < posPnl then loss else posPnl), sf)) s2 = .ok res s' →
        (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
          (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
          (s'.readU64 (fData + PflOff.totalLockedMm)).toNat := by
      intro s2 hSp2 hT2 hL2 k3
      obtain ⟨legLock, _, hl, k4⟩ := bind_ok_elim k3; have ⟨hLL, hsl⟩ := UserSecurity.loadU64_ok_pure hl; rw [hsl] at k4
      let rem2 := (loss - (if loss < posPnl then loss else posPnl)) -
        (if loss - (if loss < posPnl then loss else posPnl) < freeCap then loss - (if loss < posPnl then loss else posPnl) else freeCap)
      let lockDeb := if rem2 < legLock then rem2 else legLock
      have hTailDM : ∀ (s3 : SvmState),
          s3.stackSp = s.stackSp →
          (s3.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
            (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
          (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
            (s3.readU64 (fData + PflOff.totalLockedMm)).toNat →
          (do
            let sf ← Program.writeOffShortfall mData (rem2 - lockDeb) allowBankrupt
            let capDeb := (if loss - (if loss < posPnl then loss else posPnl) < freeCap then loss - (if loss < posPnl then loss else posPnl) else freeCap) + lockDeb
            if capDeb > 0 then
              Program.subU64At dData DexOff.totalCapital capDeb
              Program.creditMarketFromLoser dData mData capDeb
            return (posPnl - (if loss < posPnl then loss else posPnl), sf)) s3 = .ok res s' →
          (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
            (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
          (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
            (s'.readU64 (fData + PflOff.totalLockedMm)).toNat := by
        intro s3 hSp3 hBal3 kTail
        have hCfs : CpiFreeSpec (fun x => inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData 352 x) 0
            (do
              let sf ← Program.writeOffShortfall mData (rem2 - lockDeb) allowBankrupt
              let capDeb := (if loss - (if loss < posPnl then loss else posPnl) < freeCap then loss - (if loss < posPnl then loss else posPnl) else freeCap) + lockDeb
              if capDeb > 0 then
                Program.subU64At dData DexOff.totalCapital capDeb
                Program.creditMarketFromLoser dData mData capDeb
              return (posPnl - (if loss < posPnl then loss else posPnl), sf)) :=
          cfs_bind0 (cfs_writeOffShortfall_in allowBankrupt (by have := hL.mHi; have : MktOff.size.toNat = 416 := rfl; omega) (fun _ hx => Or.inr hx)) fun _ =>
          cfs_have (cfs_jp1 (d2 := 0) (fun _ => cfs_pure _) fun _ hjp =>
            cfs_ite (fun _ =>
              cfs_bind0 (cfs_subU64At_in (base := dData) (off := DexOff.totalCapital) (sz := DexOff.size.toNat) (Nat.le_of_lt hL.dHi) (by decide) (fun _ hx => Or.inl hx)) fun _ =>
              cfs_bind0 (cfs_creditMarketFromLoser_in (Nat.le_of_lt hL.dHi) (by have := hL.mHi; have : MktOff.size.toNat = 416 := rfl; omega)
                (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)) hjp)
              (fun _ => hjp ()))
        have ⟨_, _, _, _, hM⟩ := hCfs.2 s3 res s' (Nat.zero_le _) (by rw [hSp3]; exact hSpHi) kTail
        have ⟨hTeq, hLeq⟩ := hPresOfDM s3 s' fun x hLo hND hNM => hM x hLo (fun hr => hr.elim hND hNM)
        rw [hTeq, hLeq]; exact hBal3
      by_cases hld : lockDeb > 0
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hld hn)] at k4
        obtain ⟨_, sa, hsa, ka⟩ := bind_ok_elim k4; have hssa := UserSecurity.storeU64_ok_pure hsa
        obtain ⟨_, s3, hs3, kTail⟩ := bind_ok_elim ka; have ⟨hleT, hss3⟩ := UserSecurity.subU64At_ok_pure hs3
        have hLdLe : lockDeb.toNat ≤ legLock.toNat := by
          dsimp only [lockDeb]; by_cases hlt : rem2 < legLock
          · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
          · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
        have hTaEq : sa.readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) := by
          rw [hssa]; exact UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; omega) (by have := hL.pHi; omega) (Or.inr (by omega))
        have hL3 : (s3.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat = legLock.toNat - lockDeb.toNat := by
          rw [hss3, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; omega) (by have := hL.pHi; omega) (Or.inl (by omega)),
              hssa, UserSecurity.readU64_writeU64_same_pure, UserSecurity.u64_sub_toNat_noWrap' legLock lockDeb hLdLe]
        have hT3 : (s3.readU64 (fData + PflOff.totalLockedMm)).toNat = (s2.readU64 (fData + PflOff.totalLockedMm)).toNat - lockDeb.toNat := by
          rw [hss3, UserSecurity.readU64_writeU64_same_pure, UserSecurity.u64_sub_toNat_noWrap' _ _ hleT, hTaEq]
        rw [hTaEq] at hleT
        have hleT' : lockDeb.toNat ≤ (s2.readU64 (fData + PflOff.totalLockedMm)).toNat := hleT
        exact hTailDM s3 (by rw [hss3, hssa]; exact hSp2) (by rw [hL3, hT3, ← hT2, ← hL2, ← hLL]; omega) kTail
      · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hld)] at k4
        exact hTailDM s2 hSp2 (by rw [hT2, hL2]) k4
    by_cases hfd : (if loss - (if loss < posPnl then loss else posPnl) < freeCap then loss - (if loss < posPnl then loss else posPnl) else freeCap) > 0
    · simp only [hfd, ↓reduceIte] at k2
      obtain ⟨_, s2, hs2, k3⟩ := bind_ok_elim k2; have hss2 := UserSecurity.storeU64_ok_pure hs2
      exact hStep2 s2 (by rw [hss2]; exact hSp1)
        (by rw [hss2, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; omega) (by have := hL.pHi; omega) (Or.inr (by omega)), hT1])
        (by rw [hss2, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; omega) (by have := hL.pHi; omega) (Or.inl (by omega)), hL1]) k3
    · simp only [hfd, ↓reduceIte] at k2; exact hStep2 s1 hSp1 hT1 hL1 k2
  unfold Program.settleFirewallLoss at h
  by_cases hpb : (if loss < posPnl then loss else posPnl) > 0
  · simp only [hpb, ↓reduceIte] at h
    obtain ⟨_, s1, hs1, k1⟩ := bind_ok_elim h; have ⟨_, hss1⟩ := UserSecurity.subU64At_ok_pure hs1
    have hM : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData 352 x → s1.mem x = s.mem x := fun x _ _ hNM => by
      rw [hss1]
      have h240 := u64_add_toNat_noWrap (a := mData) (b := MktOff.totalPosPnl) (by have := hL.mHi; have : MktOff.totalPosPnl.toNat = 240 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
      exact UserSecurity.mem_writeU64_outside_pure s _ x _ (by rw [h240]; have := hL.mHi; have : MktOff.totalPosPnl.toNat = 240 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
        (fun ⟨ha, hb⟩ => hNM ⟨by rw [h240] at ha; have : MktOff.totalPosPnl.toNat = 240 := rfl; omega, by rw [h240] at hb; have : MktOff.totalPosPnl.toNat = 240 := rfl; omega⟩)
    have ⟨hT1, hL1⟩ := hPresOfDM s s1 hM
    exact hStep1 s1 (by rw [hss1]; rfl) hT1 hL1 k1
  · simp only [hpb, ↓reduceIte] at h; exact hStep1 s rfl rfl rfl h

/-- **Master Compiled `settleAndRefreshLeg` Firewall & Other-Legs Lemma**:
    Proves BOTH exact other-legs locked-MM conservation (`L' + T = L + T'`, implying the P1 firewall
    `(F₀ + T₀) - (F₀ + L₀) ≤ F' + T'`) AND 100% bit-identity of EVERY other leg `j ≠ slotIdx`! -/
theorem settleAndRefreshLeg_lock_balance_and_otherLegs
    {dData mData fData slotIdx curSlot shortfall : UInt64} {forceHaircut allowBankrupt : Bool}
    {s s' : SvmState}
    (hL : UserSecurity.ValidLayout1 dData mData fData)
    (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut allowBankrupt s = .ok shortfall s') :
    (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
      (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
    (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
    (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
      s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
        s.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) := by
  have hAccEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  have hLb := legPtrAt_toNat hL.pHi hSl
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have h16 := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; have := hL.pHi; omega)
  have h88 := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by have : PflOff.capital.toNat = 88 := rfl; have := hL.pHi; omega)
  have h96 := u64_add_toNat_noWrap (a := Program.legPtrAt fData slotIdx) (b := LegOff.lockedMm) (by have : LegOff.lockedMm.toNat = 96 := rfl; have := hL.pHi; omega)
  have hTLk16 : PflOff.totalLockedMm.toNat = 16 := rfl
  have hCap88 : PflOff.capital.toNat = 88 := rfl
  have hL96 : LegOff.lockedMm.toNat = 96 := rfl
  -- Part 2 (all other legs bit-identical) directly from `cfs_settleAndRefreshLeg_hl`!
  have hOth : ∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
      s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
        s.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) := by
    let R : UInt64 → Prop := fun x =>
      inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData 248 x ∨
      inSpanNat fData PflOff.headerSize.toNat x ∨ inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x
    have hCfs := cfs_settleAndRefreshLeg_hl (R := R) (curSlot := curSlot) forceHaircut allowBankrupt
      (Nat.le_of_lt hL.dHi) (by have := hL.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hL.pHi hSl
      (fun _ hx => Or.inl hx) (fun _ hx => Or.inr (Or.inl hx))
      (fun _ hx => Or.inr (Or.inr (Or.inl hx))) (fun _ hx => Or.inr (Or.inr (Or.inr hx)))
    have ⟨_, _, _, _, hMem⟩ := hCfs.2 s shortfall s' (by omega) hSpHi h
    intro j hj hne off hoff
    have ⟨hNH, hNL, hInP⟩ := other_leg_not_in_hdr_or_leg hL.pHi hSl hj hne hoff
    have hLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off).toNat := by
      unfold inSpanNat at hInP; have := hL.pLo; omega
    apply hMem _ hLo
    rintro (hD | hMk | hH | hLg)
    · have hDP := hL.dp; unfold UserSecurity.spansDisjoint at hDP; unfold inSpanNat at hD hInP; rcases hDP with d | d <;> omega
    · have hMP := hL.mp; unfold UserSecurity.spansDisjoint at hMP; unfold inSpanNat at hMk hInP; have : MktOff.size.toNat = 416 := rfl; rcases hMP with d | d <;> omega
    · exact hNH hH
    · exact hNL hLg
  refine ⟨?_, hOth⟩
  -- Part 1 (`L' + T = L + T'`) by peeling `settleAndRefreshLeg` into (loss/gain) → `realizeWinnerPnl` → `syncLegMargins`!
  have hTailBal : ∀ (st : SvmState) (p sf : UInt64),
      56 ≤ st.stackSp.toNat → st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (st.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
        (st.readU64 (fData + PflOff.totalLockedMm)).toNat →
      (do
        let __x ← Program.realizeWinnerPnl dData mData fData p curSlot forceHaircut
        have posPnl : UInt64 := __x
        storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl posPnl
        Program.syncLegMargins mData fData slotIdx curSlot
        pure sf) st = .ok shortfall s' →
      (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
        (s'.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    intro st p sf hStLo hStHi hBalSt hT
    obtain ⟨p', sr, hr, kr⟩ := bind_ok_elim hT
    obtain ⟨_, sp, hp, kp⟩ := bind_ok_elim kr; have hssp := UserSecurity.storeU64_ok_pure hp
    obtain ⟨_, ss, hs, ks⟩ := bind_ok_elim kp; cases ks
    have hCfsR := cfs_realizeWinnerPnl_cap (R := fun x => inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData 248 x ∨ inSpanNat (fData + PflOff.capital) 8 x)
      (posPnl := p) (curSlot := curSlot) forceHaircut (Nat.le_of_lt hL.dHi) (by have := hL.mHi; have : MktOff.size.toNat = 416 := rfl; omega)
      (by have := hL.pHi; have : PflOff.headerSize.toNat = 144 := rfl; omega)
      (fun _ hx => Or.inl hx) (fun _ hx => Or.inr (Or.inl hx)) (fun _ hx => Or.inr (Or.inr hx))
    have ⟨_, _, hSpRLe, hSpRDrop, hMR⟩ := hCfsR.2 st p' sr (by omega) hStHi hr
    have hNotR : ∀ (q : UInt64), (q = fData + PflOff.totalLockedMm ∨ q = Program.legPtrAt fData slotIdx + LegOff.lockedMm) →
        sr.readU64 q = st.readU64 q := fun q hq => by
      have hQ : q.toNat = fData.toNat + 16 ∨ q.toNat = fData.toNat + 144 + slotIdx.toNat * 104 + 96 := by
        rcases hq with rfl | rfl
        · left; omega
        · right; omega
      refine readU64_eq_of_memEqRange (by have := hL.pHi; rcases hQ with h' | h' <;> omega) fun x hx => ?_
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; have hPLo := hL.pLo
      apply hMR x (by rcases hQ with h' | h' <;> omega)
      rintro (hD | hMk | hC)
      · have hDP := hL.dp; unfold UserSecurity.spansDisjoint at hDP; unfold inSpanNat at hD; rcases hDP with d | d <;> (rcases hQ with h' | h' <;> omega)
      · have hMP := hL.mp; unfold UserSecurity.spansDisjoint at hMP; unfold inSpanNat at hMk; have : MktOff.size.toNat = 416 := rfl; rcases hMP with d | d <;> (rcases hQ with h' | h' <;> omega)
      · unfold inSpanNat at hC; rw [h88] at hC; rcases hQ with h' | h' <;> omega
    have h64l := u64_add_toNat_noWrap (a := Program.legPtrAt fData slotIdx) (b := LegOff.posPnl) (by have : LegOff.posPnl.toNat = 64 := rfl; have := hL.pHi; omega)
    have hTP : sp.readU64 (fData + PflOff.totalLockedMm) = st.readU64 (fData + PflOff.totalLockedMm) := by
      rw [hssp, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; have : LegOff.posPnl.toNat = 64 := rfl; omega) (by have := hL.pHi; omega) (Or.inr (by have : LegOff.posPnl.toNat = 64 := rfl; omega)),
          hNotR _ (Or.inl rfl)]
    have hLP : sp.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = st.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) := by
      rw [hssp, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; have : LegOff.posPnl.toNat = 64 := rfl; omega) (by have := hL.pHi; omega) (Or.inl (by have : LegOff.posPnl.toNat = 64 := rfl; omega)),
          hNotR _ (Or.inr rfl)]
    have hSpP : sp.stackSp = sr.stackSp := by rw [hssp]; rfl
    have hSync := syncLegMargins_lock_balance (by have := hL.pLo; omega) hL.pHi hSl (by rw [hSpP]; omega) (by rw [hSpP]; exact Nat.le_trans hSpRLe hStHi) hs
    rw [hTP, hLP] at hSync
    exact lock_balance_trans hBalSt hSync
  unfold Program.settleAndRefreshLeg at h
  obtain ⟨side, _, h1, k1⟩ := bind_ok_elim h; rw [(UserSecurity.loadU8_ok_pure h1).2] at k1
  obtain ⟨rawB, _, h2, k2⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure h2).2] at k2
  obtain ⟨posPnl0, _, h3, k3⟩ := bind_ok_elim k2; rw [(UserSecurity.loadU64_ok_pure h3).2] at k3
  by_cases hOpen : (side != SIDE_FLAT && rawB > 0) = true
  · simp only [hOpen, ↓reduceIte] at k3
    obtain ⟨kSide, _, h4, k4⟩ := bind_ok_elim k3; rw [(UserSecurity.loadU64_ok_pure h4).2] at k4
    obtain ⟨entryK, _, h5, k5⟩ := bind_ok_elim k4; rw [(UserSecurity.loadU64_ok_pure h5).2] at k5
    have hEKStep : ∀ (st : SvmState) (p sf : UInt64),
        56 ≤ st.stackSp.toNat → st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (st.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
          (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
          (st.readU64 (fData + PflOff.totalLockedMm)).toNat →
        (do
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK kSide
          let __x ← Program.realizeWinnerPnl dData mData fData p curSlot forceHaircut
          have posPnl : UInt64 := __x
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl posPnl
          Program.syncLegMargins mData fData slotIdx curSlot
          pure sf) st = .ok shortfall s' →
        (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
          (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat +
          (s'.readU64 (fData + PflOff.totalLockedMm)).toNat := by
      intro st p sf hStLo hStHi hBalSt kEK
      obtain ⟨_, sEK, hEK, kTail⟩ := bind_ok_elim kEK; have hsEK := UserSecurity.storeU64_ok_pure hEK
      have h56l := u64_add_toNat_noWrap (a := Program.legPtrAt fData slotIdx) (b := LegOff.entryK) (by have : LegOff.entryK.toNat = 56 := rfl; have := hL.pHi; omega)
      have hTEK : sEK.readU64 (fData + PflOff.totalLockedMm) = st.readU64 (fData + PflOff.totalLockedMm) := by
        rw [hsEK]; exact UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; have : LegOff.entryK.toNat = 56 := rfl; omega) (by have := hL.pHi; omega) (Or.inr (by have : LegOff.entryK.toNat = 56 := rfl; omega))
      have hLEK : sEK.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = st.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) := by
        rw [hsEK]; exact UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by have := hL.pHi; have : LegOff.entryK.toNat = 56 := rfl; omega) (by have := hL.pHi; omega) (Or.inl (by have : LegOff.entryK.toNat = 56 := rfl; omega))
      exact hTailBal sEK p sf (by rw [hsEK]; exact hStLo) (by rw [hsEK]; exact hStHi) (by rw [hTEK, hLEK]; exact hBalSt) kTail
    have hPresM : ∀ (st1 st2 : SvmState),
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat mData 352 x → st2.mem x = st1.mem x) →
        st2.readU64 (fData + PflOff.totalLockedMm) = st1.readU64 (fData + PflOff.totalLockedMm) ∧
        st2.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = st1.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) := fun st1 st2 hMem => by
      have hMP := hL.mp; unfold UserSecurity.spansDisjoint at hMP; have : MktOff.size.toNat = 416 := rfl; have hPLo := hL.pLo; have hPHi := hL.pHi
      refine ⟨readU64_eq_of_memEqRange (by omega) fun x hx => hMem x (by unfold inSpan at hx; omega) (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; have : (8 : UInt64).toNat = 8 := rfl; rcases hMP with d | d <;> omega),
              readU64_eq_of_memEqRange (by omega) fun x hx => hMem x (by unfold inSpan at hx; omega) (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; have : (8 : UInt64).toNat = 8 := rfl; rcases hMP with d | d <;> omega)⟩
    by_cases hGain : kSide > entryK
    · simp only [hGain, ↓reduceIte] at k5
      obtain ⟨rg, sg1, hg1, kg1⟩ := bind_ok_elim k5
      have ⟨_, _, hSp1Le, hSp1Drop, hM1⟩ := (cfs_mulDiv64Sat (R := fun _ => False) _ _ _).2 s rg sg1 (by omega) hSpHi hg1
      obtain ⟨p', sg2, hg2, kg2⟩ := bind_ok_elim kg1
      have ⟨_, _, hSp2Le, hSp2Drop, hM2⟩ := (cfs_creditSatGain_in (R := fun x => inSpanNat mData 352 x)
        (by have := hL.mHi; have : MktOff.size.toNat = 416 := rfl; omega) (fun _ hx => hx)).2 sg1 p' sg2 (Nat.zero_le _) (Nat.le_trans hSp1Le hSpHi) hg2
      have ⟨hT, hL'⟩ := hPresM s sg2 fun x hLo hNM => (hM2 x hLo hNM).trans (hM1 x hLo id)
      exact hEKStep sg2 p' 0 (by omega) (Nat.le_trans hSp2Le (Nat.le_trans hSp1Le hSpHi)) (by rw [hT, hL']) kg2
    · simp only [hGain, ↓reduceIte] at k5
      by_cases hLoss : entryK > kSide
      · simp only [hLoss, ↓reduceIte] at k5
        obtain ⟨loss, sl1, hl1, kl1⟩ := bind_ok_elim k5
        have ⟨_, _, hSp1Le, hSp1Drop, hM1⟩ := (cfs_mulDiv64CeilSat (R := fun _ => False) _ _ _).2 s loss sl1 (by omega) hSpHi hl1
        obtain ⟨prevF, _, hl2, kl2⟩ := bind_ok_elim kl1; rw [(UserSecurity.loadU64_ok_pure hl2).2] at kl2
        obtain ⟨⟨pp', sf'⟩, sl3, hl3, kl3⟩ := bind_ok_elim kl2
        have ⟨_, _, hSp3Le, hSp3Drop, _⟩ := (cfs_settleFirewallLoss_in allowBankrupt (Nat.le_of_lt hL.dHi) (by have := hL.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hL.pHi hSl
          (R := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)).2 sl1 (pp', sf') sl3 (Nat.zero_le _) (Nat.le_trans hSp1Le hSpHi) hl3
        have hBal3 := settleFirewallLoss_lock_balance hL hSl (Nat.le_trans hSp1Le hSpHi) hl3
        have ⟨hT1, hL1⟩ := hPresM s sl1 fun x hLo _ => hM1 x hLo id
        rw [hT1, hL1] at hBal3
        obtain ⟨curF, _, hl4, kl4⟩ := bind_ok_elim kl3; rw [(UserSecurity.loadU64_ok_pure hl4).2] at kl4
        by_cases hRamp : (sf' > 0 || curF < prevF) = true
        · simp only [hRamp, ↓reduceIte] at kl4
          obtain ⟨_, sl5, hl5, kl5⟩ := bind_ok_elim kl4; have hsl5 := UserSecurity.storeU64_ok_pure hl5
          have h152 := u64_add_toNat_noWrap (a := mData) (b := MktOff.lastRampSlot) (by have := hL.mHi; have : MktOff.lastRampSlot.toNat = 152 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
          have ⟨hT5, hL5⟩ := hPresM sl3 sl5 fun x _ hNM => by
            rw [hsl5]
            exact UserSecurity.mem_writeU64_outside_pure sl3 _ x _ (by rw [h152]; have := hL.mHi; have : MktOff.lastRampSlot.toNat = 152 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
              (fun ⟨ha, hb⟩ => hNM ⟨by rw [h152] at ha; have : MktOff.lastRampSlot.toNat = 152 := rfl; omega, by rw [h152] at hb; have : MktOff.lastRampSlot.toNat = 152 := rfl; omega⟩)
          have hSp5 : sl5.stackSp = sl3.stackSp := by rw [hsl5]; rfl
          exact hEKStep sl5 pp' sf' (by rw [hSp5]; omega) (by rw [hSp5]; exact Nat.le_trans hSp3Le (Nat.le_trans hSp1Le hSpHi)) (by rw [hT5, hL5]; exact hBal3) kl5
        · simp only [hRamp, Bool.false_eq_true, ↓reduceIte] at kl4
          exact hEKStep sl3 pp' sf' (by omega) (Nat.le_trans hSp3Le (Nat.le_trans hSp1Le hSpHi)) hBal3 kl4
      · simp only [hLoss, ↓reduceIte] at k5
        exact hEKStep s posPnl0 0 (by omega) hSpHi rfl k5
  · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at k3
    exact hTailBal s posPnl0 0 (by omega) hSpHi rfl k3

/-! ===========================================================================
    SECTION 3: COMPILED HANDLER BOUNDED-EVENT LEMMAS (OPS 10, 11, 12, 13, 15, 17, 23)
    =========================================================================== -/

private theorem ite_jp_bind_elim {α β : Type} {c : Prop} [Decidable c]
    {m1 m2 : SolanaM α} {jp : α → SolanaM β} {s s' : SvmState} {r : β}
    (h : (if c then m1 >>= jp else m2 >>= jp) s = .ok r s') :
    ∃ (a : α) (s1 : SvmState), (if c then m1 else m2) s = .ok a s1 ∧ jp a s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢; exact bind_ok_elim h
  · simp only [hc, ↓reduceIte] at h ⊢; exact bind_ok_elim h

private theorem readU64_writeU8_disjoint (s : SvmState) (p q : UInt64) (v : UInt8)
    (hQNW : q.toNat + 8 ≤ 2 ^ 64) (hDisj : p.toNat < q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU8 p v).readU64 q = s.readU64 q :=
  readU64_eq_of_memEqRange hQNW fun x hx =>
    UserSecurity.mem_writeU8_other s p x v fun heq => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; rw [heq] at hx; rcases hDisj with h | h <;> omega

private theorem cfs_sweepResolvedDust_in {R : UInt64 → Prop} {dData mData : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData MktOff.size.toNat x → R x) :
    CpiFreeSpec R 0 (Program.sweepResolvedDust dData mData) := by
  have hJp : ∀ _ : Unit, CpiFreeSpec R 0 (do
      if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
        storeU64 mData MktOff.insFronted 0
        if (← loadU64 mData MktOff.totalInsShares) == 0 then
          let orphanIns ← loadU64 mData MktOff.insurance
          if orphanIns > 0 then
            storeU64 mData MktOff.insurance 0
            Program.subU64At dData DexOff.totalInsurance orphanIns
            Program.addU64At dData DexOff.totalSurplus orphanIns) := fun _ =>
    cfs_bind0 (cfs_loadU8 mData _) fun _ => cfs_ite (fun _ =>
      cfs_bind0 (cfs_storeU64_in (off := MktOff.insFronted) (sz := MktOff.size.toNat) hMNW (by decide) hMkt) fun _ =>
      cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_ite (fun _ =>
        cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_ite (fun _ =>
          cfs_bind0 (cfs_storeU64_in (off := MktOff.insurance) (sz := MktOff.size.toNat) hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_subU64At_in (off := DexOff.totalInsurance) (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
          cfs_addU64At_in (off := DexOff.totalSurplus) (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ => cfs_pure ())
        fun _ => cfs_pure ())
      fun _ => cfs_pure ()
  unfold Program.sweepResolvedDust
  exact cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_ite (fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ =>
      cfs_have (cfs_ite (fun _ =>
        cfs_bind0 (cfs_storeU64_in (off := MktOff.realizedPool) (sz := MktOff.size.toNat) hMNW (by decide) hMkt) fun _ =>
        cfs_bind0 (cfs_subU64At_in (off := DexOff.totalResidual) (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
        cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_ite (fun _ =>
          cfs_bind0 (cfs_addU64At_in (off := MktOff.insurance) (sz := MktOff.size.toNat) hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_addU64At_in (off := DexOff.totalInsurance) (sz := DexOff.size.toNat) hDNW (by decide) hDex) hJp)
          (fun _ => cfs_bind0 (cfs_addU64At_in (off := DexOff.totalSurplus) (sz := DexOff.size.toNat) hDNW (by decide) hDex) hJp))
        fun _ => hJp ()))
    fun _ => cfs_pure ()

private theorem cfs_proportionalRawRedU64 {R : UInt64 → Prop} (q rL rS oS : UInt64) :
    CpiFreeSpec R 8 (Program.proportionalRawRedU64 q rL rS oS) := by
  unfold Program.proportionalRawRedU64
  exact cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)) fun _ =>
    cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)) fun _ =>
      cfs_bind_r0 (cfs_mulDiv64Ceil q rS oS) fun _ => cfs_pure _

private theorem cfs_legCloseCapU64 {R : UInt64 → Prop} (mData pData mid : UInt64) (tSide : UInt8) :
    CpiFreeSpec R 8 (Program.legCloseCapU64 mData pData mid tSide) := by
  unfold Program.legCloseCapU64
  exact cfs_bind0 (cfs_findLegLoop pData mid 8 0 (by decide)) fun _ =>
    cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
      cfs_have (cfs_bind0 (cfs_loadU8 _ _) fun _ =>
        cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
          cfs_bind0 (cfs_loadU64 _ _) fun _ =>
            cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
              cfs_bind0 (cfs_loadU64 mData _) fun _ =>
              cfs_bind0 (cfs_loadU64 mData _) fun _ =>
                cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
                  cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)) fun _ =>
                    cfs_bind_r0 (cfs_mulDiv64Ceil _ _ _) fun _ => cfs_pure _)

private theorem findLegLoop_active_ne_zero' (pData mid slotIdx : UInt64) (s : SvmState)
    (hL : Program.findLegLoop pData mid 0 s = .ok slotIdx s) (hLt : slotIdx.toNat < MAX_LEGS.toNat) :
    s.readU8 (Program.legPtrAt pData slotIdx + LegOff.active) ≠ 0 :=
  (T2.findLegLoop_found_active pData mid 0 hL hLt).2.1

/-- **Compiled Op 10 (`handleRefreshLeg`) Bounded Event Lemma**:
    Proves `status ∈ {STATUS_ACTIVE, STATUS_WINDDOWN}`, active leg `slotIdx < 8` on `mkt`,
    exact locked-MM conservation `L' + T = L + T'` (implying P1 firewall loss bound),
    and 100% byte-identity of ALL other 7 legs `j ≠ slotIdx`! -/
theorem compiled_op10_bounded_refreshLeg {input : Ptr} {s s' : SvmState}
    (hSpLo : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleRefreshLeg input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∨
       s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN) ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      (UserSecurity.ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
       ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat → (AccountView.keyPtr mkt).toNat + 32 < 2 ^ 64 →
       let fData := AccountView.dataPtr pfl
       let lp := Program.legPtrAt fData slotIdx
       s.readU8 (lp + LegOff.active) ≠ 0 ∧
       LeanSVM.Verify.readPubkey s (lp + LegOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
       (s'.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
         (s.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
       (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
         s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
           s.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off))) := by
  have hAccEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  unfold Program.handleRefreshLeg at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨mkt, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h2; subst s2
  obtain ⟨pfl, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨ndD, _⟩ := ChainLift.perc_requireNonDup_ok h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨ndM, _⟩ := ChainLift.perc_requireNonDup_ok h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨ndP, _⟩ := ChainLift.perc_requireNonDup_ok h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h14; subst s14
  obtain ⟨st, s15, h15, k⟩ := bind_ok_elim k; have ⟨hst, _⟩ := UserSecurity.loadU8_ok_pure h15; subst s15
  obtain ⟨_, s16, h16, k⟩ := bind_ok_elim k; have ⟨hStOk, _⟩ := UserSecurity.require_ok_elim h16; subst s16
  have hStDisj : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∨
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN := by
    rw [← hst]; rcases Bool.or_eq_true _ _ |>.mp hStOk with hA | hW
    · exact Or.inl (beq_iff_eq.mp hA)
    · exact Or.inr (beq_iff_eq.mp hW)
  obtain ⟨curSlot, a1, ha1, k⟩ := bind_ok_elim k
  have ⟨_, _, hSp1Le, hSp1Drop, hM1⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot a1 (by omega) hSpHi ha1
  obtain ⟨mid, a2, ha2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
  obtain ⟨slotIdx, a3, ha3, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha3; subst a3
  obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim ha4; subst a4
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have hActA1 := findLegLoop_active_ne_zero' _ mid slotIdx a1 ha3 hSlLt
  obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k; have ⟨_, hMkEqA1⟩ := requireKeyEq_ok ha5; subst a5
  obtain ⟨optFlag, a6, ha6, k⟩ := ite_jp_bind_elim k
  have ha6Eq : a6 = a1 := by
    by_cases hlen : ix.len >= 2
    · rw [ite_eq_left_iff.mpr (fun h => absurd hlen h)] at ha6; exact (UserSecurity.loadU8_ok_pure ha6).2
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hlen)] at ha6; cases ha6; rfl
  subst a6
  refine ⟨n, dex, mkt, pfl, ix, progId, slotIdx, h0, h2, h3, ndD, ndM, ndP, hStDisj, hSlLt, fun hL hMkLo hMkHi => ?_⟩
  let fData := AccountView.dataPtr pfl
  have hPLo' : ACC_MEM_LO.toNat ≤ fData.toNat := by have := hL.pLo; change UserSecurity.ACC_MEM_LO.toNat ≤ fData.toNat at this; omega
  have hPHi' : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hL.pHi
  have hLb : (Program.legPtrAt fData slotIdx).toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hPHi' hSlLt
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hS : PflOff.legStride.toNat = 104 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl
  have hTLk16 : PflOff.totalLockedMm.toNat = 16 := rfl; have hL96 : LegOff.lockedMm.toNat = 96 := rfl
  have hActS : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 := by
    change s.mem _ ≠ 0
    rwa [← hM1 _ (by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; omega) id]
  have hMkS : LeanSVM.Verify.readPubkey s (Program.legPtrAt fData slotIdx + LegOff.market) =
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := by
    have hOff := u64_add_toNat_noWrap (a := Program.legPtrAt fData slotIdx) (b := LegOff.market) (by have : LegOff.market.toNat = 16 := rfl; omega)
    have h1' := ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) (by rw [hOff]; omega)
      (by rw [hOff]; have : LegOff.market.toNat = 16 := rfl; omega) (fun x hx _ => hM1 x hx id)
    exact h1'.symm.trans (hMkEqA1.symm.trans (ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) hMkLo hMkHi (fun x hx _ => hM1 x hx id)))
  have hA1Pfl : ∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → a1.mem x = s.mem x := fun x hx =>
    hM1 x (by unfold inSpanNat at hx; omega) id
  have h16 := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by omega)
  have h96 := u64_add_toNat_noWrap (a := Program.legPtrAt fData slotIdx) (b := LegOff.lockedMm) (by omega)
  have hA1TLk : a1.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (by rw [h16]; omega) fun x hx => hA1Pfl x (by unfold inSpan at hx; unfold inSpanNat; rw [h16] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hA1LLk : a1.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) :=
    readU64_eq_of_memEqRange (by rw [h96]; omega) fun x hx => hA1Pfl x (by unfold inSpan at hx; unfold inSpanNat; rw [h96] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  refine ⟨hActS, hMkS, ?_⟩
  by_cases hOpt2 : (optFlag == 2) = true
  · replace k := ite_true_exec hOpt2 k
    obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU8_ok_pure hb1).2; subst b1
    obtain ⟨_, b2, hb2, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hb2).2; subst b2
    obtain ⟨_, b3, hb3, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hb3).2; subst b3
    obtain ⟨_, b4, hb4, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hb4).2; subst b4
    obtain ⟨_, b5, hb5, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hb5).2; subst b5
    obtain ⟨_, b6, hb6, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hb6).2; subst b6
    obtain ⟨loss, b7, hb7, k⟩ := bind_ok_elim k
    have ⟨_, _, _, _, hM7⟩ := (cfs_mulDiv64CeilSat (R := fun _ => False) _ _ _).2 a1 loss b7 (by omega) (Nat.le_trans hSp1Le hSpHi) hb7
    obtain ⟨_, b8, hb8, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hb8).2; subst b8
    obtain ⟨_, b9, hb9, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hb9).2; subst b9
    obtain ⟨_, b10, hb10, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure hb10; subst b10
    obtain ⟨_, b11, hb11, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hb11).2; subst b11
    obtain ⟨_, b12, hb12, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure hb12; subst b12
    obtain ⟨_, b13, hb13, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hb13).2; subst b13
    obtain ⟨_, b14, hb14, k⟩ := bind_ok_elim k; have hsb14 := UserSecurity.storeU8_ok_pure hb14
    have hss' := UserSecurity.storeU64_ok_pure k
    have h88o : LegOff.lastRefreshSlot.toNat = 88 := rfl
    have h2o : LegOff.bankruptMark.toNat = 2 := rfl
    have h88l := u64_add_toNat_noWrap (a := Program.legPtrAt fData slotIdx) (b := LegOff.lastRefreshSlot) (by omega)
    have h2l := u64_add_toNat_noWrap (a := Program.legPtrAt fData slotIdx) (b := LegOff.bankruptMark) (by omega)
    have hMemB : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x →
        s'.mem x = s.mem x := fun x hxLo hNL => by
      rw [hss', UserSecurity.mem_writeU64_outside_pure b14 _ x _ (by rw [h88l]; omega)
            (fun ⟨h1', h2'⟩ => hNL ⟨by rw [h88l] at h1'; omega, by rw [h88l] at h2'; omega⟩),
          hsb14, UserSecurity.mem_writeU8_other b7 _ x _ (fun heq => hNL ⟨by rw [heq, h2l]; omega, by rw [heq, h2l]; omega⟩),
          hM7 x hxLo id, hM1 x hxLo id]
    refine ⟨?_, fun j hj hne off hoff => ?_⟩
    · have hTEq : s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (by rw [h16]; omega) fun x hx =>
          hMemB x (by unfold inSpan at hx; rw [h16] at hx; omega)
            (fun hNL => by unfold inSpan at hx; unfold inSpanNat at hNL; rw [h16] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hLEq : s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) := by
        have hPHi0 : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := hL.pHi
        have hLb' : (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx).toNat = (AccountView.dataPtr pfl).toNat + 144 + slotIdx.toNat * 104 := hLb
        have h88l' : (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lastRefreshSlot).toNat = (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx).toNat + 88 := h88l
        have h2l' : (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.bankruptMark).toNat = (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx).toNat + 2 := h2l
        have h96' : (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm).toNat = (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx).toNat + 96 := h96
        have hss0 : s' = b14.writeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lastRefreshSlot) curSlot := hss'
        have hsb0 : b14 = b7.writeU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.bankruptMark) 1 := hsb14
        change s'.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm) = s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)
        rw [hss0, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h88l']; omega) (by rw [h96']; omega) (Or.inl (by omega)),
            hsb0, readU64_writeU8_disjoint _ _ _ _ (by rw [h96']; omega) (Or.inl (by omega))]
        exact (readU64_eq_of_memEqRange (by rw [h96']; omega) fun x hx =>
          hM7 x (by unfold inSpan at hx; rw [h96'] at hx; have := hL.pLo; omega) id).trans hA1LLk
      rw [hTEq, hLEq]
    · have ⟨_, hNL, hInP⟩ := other_leg_not_in_hdr_or_leg hPHi' hSlLt hj hne hoff
      have hInP' : inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + UInt64.ofNat off) := hInP
      exact hMemB _ (by unfold inSpanNat at hInP'; have := hL.pLo; omega) hNL
  · replace k := ite_false_exec hOpt2 k
    have hAfterOpt : ∀ (st : SvmState), st = a1 →
        (do let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) fData slotIdx curSlot (optFlag != 0) false
            Program.freeLegIfEmpty fData slotIdx) st = .ok () s' →
        (s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
          (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
        (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
          s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
            s.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) := by
      intro st hstEq kTail; subst hstEq
      obtain ⟨sf, sRef, hRef, hFree⟩ := bind_ok_elim kTail
      have ⟨hBal1, hOth1⟩ := settleAndRefreshLeg_lock_balance_and_otherLegs hL hSlLt (by omega) (Nat.le_trans hSp1Le hSpHi) hRef
      have hBal2 := freeLegIfEmpty_lock_balance hPHi' hSlLt hFree
      have hBal := lock_balance_trans hBal1 hBal2
      rw [hA1TLk, hA1LLk] at hBal
      have hCfsF := cfs_freeLegIfEmpty_hl (R := fun x => inSpanNat fData PflOff.headerSize.toNat x ∨ inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x)
        hPHi' hSlLt (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)
      have hCfsR := (cfs_settleAndRefreshLeg_hl (R := fun _ => True) (dData := AccountView.dataPtr dex) (mData := AccountView.dataPtr mkt) (fData := fData) (slotIdx := slotIdx) (curSlot := curSlot)
        (optFlag != 0) false (Nat.le_of_lt hL.dHi) (by have := hL.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hPHi' hSlLt
        (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)).2 st sf sRef (by omega) (Nat.le_trans hSp1Le hSpHi) hRef
      have ⟨_, _, _, _, hMemF⟩ := hCfsF.2 sRef () s' (Nat.zero_le _) (Nat.le_trans hCfsR.2.2.1 (Nat.le_trans hSp1Le hSpHi)) hFree
      refine ⟨hBal, fun j hj hne off hoff => ?_⟩
      have ⟨hNH, hNL, hInP⟩ := other_leg_not_in_hdr_or_leg hPHi' hSlLt hj hne hoff
      have hLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off).toNat := by
        unfold inSpanNat at hInP; omega
      exact (hMemF _ hLo (fun h => h.elim hNH hNL)).trans ((hOth1 j hj hne off hoff).trans (hA1Pfl _ hInP))
    by_cases hFH : (optFlag != 0) = true
    · replace k := ite_true_exec hFH k
      obtain ⟨_, c1, hc1, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hc1).2; subst c1
      obtain ⟨own, c2, hc2, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure hc2; subst c2
      obtain ⟨_, c3, hc3, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok hc3).2; subst c3
      obtain ⟨_, c4, hc4, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireSigner_ok_pure hc4).1; subst c4
      obtain ⟨_, c5, hc5, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure hc5).1; subst c5
      obtain ⟨_, c6, hc6, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hc6).2; subst c6
      obtain ⟨_, c7, hc7, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hc7).2; subst c7
      exact hAfterOpt a1 rfl k
    · replace k := ite_false_exec hFH k
      exact hAfterOpt a1 rfl k

private theorem tradeCore_requires_status_active_or_winddown
    {dData mData fLData fSData argsPtr : Ptr} {s s' : SvmState}
    (hCall : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    s.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∨
    s.readU8 (mData + MktOff.status) = STATUS_WINDDOWN := by
  unfold Program.tradeCore at hCall
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim hCall; have _ := (UserSecurity.loadU64_ok_pure h1).2; subst s1
  obtain ⟨mode, s2, h2, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU8_ok_pure h2).2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU8_ok_pure h3).2; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure h4).2; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure h5).2; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure h6).2; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim h7).2; subst s7
  obtain ⟨st, s8, h8, k⟩ := bind_ok_elim k; have ⟨hst, _⟩ := UserSecurity.loadU8_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure h10).2; subst s10
  by_cases hm0 : (mode == 0) = true
  · replace k := ite_true_exec hm0 k
    obtain ⟨_, _, hr, _⟩ := bind_ok_elim k; have ⟨hSt, _⟩ := UserSecurity.require_ok_elim hr
    rw [← hst]; exact Or.inl (beq_iff_eq.mp hSt)
  · replace k := ite_false_exec hm0 k
    by_cases hm1 : (mode == 1) = true
    · replace k := ite_true_exec hm1 k
      obtain ⟨_, _, hr, _⟩ := bind_ok_elim k; have ⟨hSt, _⟩ := UserSecurity.require_ok_elim hr
      rw [← hst]; rcases Bool.or_eq_true _ _ |>.mp hSt with hA | hW
      · exact Or.inl (beq_iff_eq.mp hA)
      · exact Or.inr (beq_iff_eq.mp hW)
    · replace k := ite_false_exec hm1 k
      by_cases hm23 : (mode == 2 || mode == 3) = true
      · replace k := ite_true_exec hm23 k
        obtain ⟨_, _, hr, _⟩ := bind_ok_elim k; have ⟨hSt, _⟩ := UserSecurity.require_ok_elim hr
        rw [← hst]; rcases Bool.or_eq_true _ _ |>.mp hSt with hA | hW
        · exact Or.inl (beq_iff_eq.mp hA)
        · exact Or.inr (beq_iff_eq.mp hW)
      · replace k := ite_false_exec hm23 k; obtain ⟨_, _, hf, _⟩ := bind_ok_elim k; cases hf

/-- **Compiled Op 11 (`handleTrade`) Market Status Lemma**:
    In ALL modes (`0`, `1`, `2`, `3`, and auto-netted `4`), `handleTrade` requires
    `mkt.status ∈ {STATUS_ACTIVE, STATUS_WINDDOWN}`! -/
theorem compiled_op11_status_active_or_winddown {input : Ptr} {s s' : SvmState}
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleTrade input s = .ok () s') :
    ∃ (dex mkt pflL ownerL pflS ownerSRaw : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parse6 input s = .ok (dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix, progId) s ∧
      (ACC_MEM_LO.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∨
       s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN) := by
  unfold Program.handleTrade at hCall
  obtain ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse6_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok h1).2; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok h2).2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok h3).2; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok h4).2; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok h5).2; subst s5
  obtain ⟨ownerS, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.resolveDup_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim h7).2; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireSigner_ok_pure h8).1; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireSigner_ok_pure h9).1; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyNe_ok_pure h14).1; subst s14
  obtain ⟨_, s15, h15, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h15).1; subst s15
  obtain ⟨_, s16, h16, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h16).1; subst s16
  obtain ⟨_, s17, h17, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h17).1; subst s17
  obtain ⟨_, s18, h18, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h18).1; subst s18
  obtain ⟨_, s19, h19, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h19).1; subst s19
  obtain ⟨_, s20, h20, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h20).1; subst s20
  obtain ⟨_, s21, h21, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h21).1; subst s21
  obtain ⟨_, s22, h22, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h22).1; subst s22
  obtain ⟨_, s23, h23, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h23).1; subst s23
  obtain ⟨mode, s24, h24, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU8_ok_pure h24).2; subst s24
  obtain ⟨qty, s25, h25, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure h25).2; subst s25
  obtain ⟨execPrice, s26, h26, k⟩ := ite_jp_bind_elim k
  have hs26 : s26 = s := by
    by_cases hlen : ix.len >= 18
    · rw [ite_eq_left_iff.mpr (fun h => absurd hlen h)] at h26; exact (UserSecurity.loadU64_ok_pure h26).2
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hlen)] at h26; cases h26; rfl
  subst s26
  obtain ⟨_, s27, h27, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim h27).2; subst s27
  obtain ⟨nAccs, s28, h28, k⟩ := bind_ok_elim k; unfold numAccounts at h28; have _ := (UserSecurity.rawLoadU64_ok_pure h28).2; subst s28
  obtain ⟨trailStart, s29, h29, k⟩ := ite_jp_bind_elim k
  have hs29 : s29 = s := by
    by_cases htc : (if nAccs > 6 then nAccs - 6 else 0) > 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd htc h)] at h29; exact UserSecurity.nextCursor_ok_pure h29
    · rw [ite_eq_right_iff.mpr (fun h => absurd h htc)] at h29; cases h29; rfl
  subst s29
  -- Remaining stack setup before `if mode == 4` preserves all memory above `ACC_MEM_LO`!
  have hSM : STACK_MEM_HI.toNat + 64 ≤ ACC_MEM_LO.toNat := by decide
  have hU0 : (0 : UInt64).toNat = 0 := rfl; have hU8 : (8 : UInt64).toNat = 8 := rfl
  have hU40 : (40 : UInt64).toNat = 40 := rfl
  have hA8 : ((8 : UInt64) + 7 &&& 18446744073709551608).toNat = 8 := by decide
  have hA40 : ((40 : UInt64) + 7 &&& 18446744073709551608).toNat = 40 := by decide
  obtain ⟨mktArr, t1, ht1, k⟩ := bind_ok_elim k
  have ⟨_, _, hSp1Le, hSp1D, hM1⟩ := (cfs_stackAlloc (R := fun _ => False) 8).2 s mktArr t1 (by omega) hSpHi ht1
  have hMaLo : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat := by unfold stackAlloc rawStackAlloc at ht1; cases ht1; rw [u64_sub_toNat_noWrap (by omega)]; omega
  obtain ⟨_, t2, ht2, k⟩ := bind_ok_elim k
  have ⟨_, _, hSp2Le, hSp2D, hM2⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := mkt) (by omega)).2 t1 () t2 (by omega) (Nat.le_trans hSp1Le hSpHi) ht2
  obtain ⟨fCtx, t3, ht3, k⟩ := bind_ok_elim k
  have ⟨_, _, hSp3Le, hSp3D, hM3⟩ := (cfs_stackAlloc (R := fun _ => False) 40).2 t2 fCtx t3 (by omega) (Nat.le_trans hSp2Le (Nat.le_trans hSp1Le hSpHi)) ht3
  have hFcLo : fCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by unfold stackAlloc rawStackAlloc at ht3; cases ht3; rw [u64_sub_toNat_noWrap (by omega)]; have := Nat.le_trans hSp2Le (Nat.le_trans hSp1Le hSpHi); omega
  obtain ⟨_, t4, ht4, k⟩ := bind_ok_elim k; have ⟨_, _, hSp4Le, _, hM4⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := progId) (by omega)).2 t3 () t4 (by omega) (Nat.le_trans hSp3Le (Nat.le_trans hSp2Le (Nat.le_trans hSp1Le hSpHi))) ht4
  obtain ⟨_, t5, ht5, k⟩ := bind_ok_elim k; have ⟨_, _, hSp5Le, _, hM5⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := mktArr) (by omega)).2 t4 () t5 (by omega) (Nat.le_trans hSp4Le (Nat.le_trans hSp3Le (Nat.le_trans hSp2Le (Nat.le_trans hSp1Le hSpHi)))) ht5
  obtain ⟨_, t6, ht6, k⟩ := bind_ok_elim k; have ⟨_, _, hSp6Le, _, hM6⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := 1) (by have : (16 : UInt64).toNat = 16 := rfl; omega)).2 t5 () t6 (by omega) (Nat.le_trans hSp5Le (Nat.le_trans hSp4Le (Nat.le_trans hSp3Le (Nat.le_trans hSp2Le (Nat.le_trans hSp1Le hSpHi))))) ht6
  obtain ⟨_, t7, ht7, k⟩ := bind_ok_elim k; have ⟨_, _, hSp7Le, _, hM7⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := trailStart) (by have : (24 : UInt64).toNat = 24 := rfl; omega)).2 t6 () t7 (by omega) (Nat.le_trans hSp6Le (Nat.le_trans hSp5Le (Nat.le_trans hSp4Le (Nat.le_trans hSp3Le (Nat.le_trans hSp2Le (Nat.le_trans hSp1Le hSpHi)))))) ht7
  obtain ⟨_, t8, ht8, k⟩ := bind_ok_elim k; have ⟨_, _, hSp8Le, _, hM8⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := if nAccs > 6 then nAccs - 6 else 0) (by have : (32 : UInt64).toNat = 32 := rfl; omega)).2 t7 () t8 (by omega) (Nat.le_trans hSp7Le (Nat.le_trans hSp6Le (Nat.le_trans hSp5Le (Nat.le_trans hSp4Le (Nat.le_trans hSp3Le (Nat.le_trans hSp2Le (Nat.le_trans hSp1Le hSpHi))))))) ht8
  have hT8Hi : t8.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp8Le (Nat.le_trans hSp7Le (Nat.le_trans hSp6Le (Nat.le_trans hSp5Le (Nat.le_trans hSp4Le (Nat.le_trans hSp3Le (Nat.le_trans hSp2Le (Nat.le_trans hSp1Le hSpHi)))))))
  have hT8Lo : 400 ≤ t8.stackSp.toNat := by
    have : t8.stackSp = t3.stackSp := by
      rw [UserSecurity.storeU64_ok_pure ht8, UserSecurity.storeU64_ok_pure ht7, UserSecurity.storeU64_ok_pure ht6,
          UserSecurity.storeU64_ok_pure ht5, UserSecurity.storeU64_ok_pure ht4]; rfl
    rw [this]; omega
  obtain ⟨args, t9, ht9, k⟩ := bind_ok_elim k
  have ⟨_, _, hSp9Le, hSp9D, hM9⟩ := (cfs_stackAlloc (R := fun _ => False) 40).2 t8 args t9 (by omega) hT8Hi ht9
  have hArLo : args.toNat + 40 ≤ STACK_MEM_HI.toNat := by unfold stackAlloc rawStackAlloc at ht9; cases ht9; rw [u64_sub_toNat_noWrap (by omega)]; omega
  obtain ⟨_, t10, ht10, k⟩ := bind_ok_elim k; have ⟨_, _, hSp10Le, _, hM10⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := AccountView.keyPtr mkt) (by omega)).2 t9 () t10 (by omega) (Nat.le_trans hSp9Le hT8Hi) ht10
  obtain ⟨_, t11, ht11, k⟩ := bind_ok_elim k; have ⟨_, _, hSp11Le, _, hM11⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := mode.toUInt64) (by omega)).2 t10 () t11 (by omega) (Nat.le_trans hSp10Le (Nat.le_trans hSp9Le hT8Hi)) ht11
  obtain ⟨_, t12, ht12, k⟩ := bind_ok_elim k; have ⟨_, _, hSp12Le, _, hM12⟩ := (cfs_storeU8_stack (R := fun _ => False) (v := 1) (by have : (9 : UInt64).toNat = 9 := rfl; omega)).2 t11 () t12 (by omega) (Nat.le_trans hSp11Le (Nat.le_trans hSp10Le (Nat.le_trans hSp9Le hT8Hi))) ht12
  obtain ⟨_, t13, ht13, k⟩ := bind_ok_elim k; have ⟨_, _, hSp13Le, _, hM13⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := qty) (by have : (16 : UInt64).toNat = 16 := rfl; omega)).2 t12 () t13 (by omega) (Nat.le_trans hSp12Le (Nat.le_trans hSp11Le (Nat.le_trans hSp10Le (Nat.le_trans hSp9Le hT8Hi)))) ht13
  obtain ⟨_, t14, ht14, k⟩ := bind_ok_elim k; have ⟨_, _, hSp14Le, _, hM14⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := execPrice) (by have : (24 : UInt64).toNat = 24 := rfl; omega)).2 t13 () t14 (by omega) (Nat.le_trans hSp13Le (Nat.le_trans hSp12Le (Nat.le_trans hSp11Le (Nat.le_trans hSp10Le (Nat.le_trans hSp9Le hT8Hi))))) ht14
  obtain ⟨_, t15, ht15, k⟩ := bind_ok_elim k; have ⟨_, _, hSp15Le, _, hM15⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := fCtx) (by have : (32 : UInt64).toNat = 32 := rfl; omega)).2 t14 () t15 (by omega) (Nat.le_trans hSp14Le (Nat.le_trans hSp13Le (Nat.le_trans hSp12Le (Nat.le_trans hSp11Le (Nat.le_trans hSp10Le (Nat.le_trans hSp9Le hT8Hi)))))) ht15
  have hT15Hi : t15.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp15Le (Nat.le_trans hSp14Le (Nat.le_trans hSp13Le (Nat.le_trans hSp12Le (Nat.le_trans hSp11Le (Nat.le_trans hSp10Le (Nat.le_trans hSp9Le hT8Hi))))))
  have hT15Lo : 300 ≤ t15.stackSp.toNat := by
    have : t15.stackSp = t9.stackSp := by
      rw [UserSecurity.storeU64_ok_pure ht15, UserSecurity.storeU64_ok_pure ht14, UserSecurity.storeU64_ok_pure ht13,
          UserSecurity.storeU8_ok_pure ht12, UserSecurity.storeU64_ok_pure ht11, UserSecurity.storeU64_ok_pure ht10]; rfl
    rw [this]; omega
  have hT15Mem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t15.mem x = s.mem x := fun x hx =>
    (hM15 x hx id).trans ((hM14 x hx id).trans ((hM13 x hx id).trans ((hM12 x hx id).trans
      ((hM11 x hx id).trans ((hM10 x hx id).trans ((hM9 x hx id).trans ((hM8 x hx id).trans
        ((hM7 x hx id).trans ((hM6 x hx id).trans ((hM5 x hx id).trans ((hM4 x hx id).trans
          ((hM3 x hx id).trans ((hM2 x hx id).trans (hM1 x hx id))))))))))))))
  refine ⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix, progId, h0, fun hMLo hMHi => ?_⟩
  have hStAddr : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr mkt + MktOff.status).toNat := by
    have h4 := u64_add_toNat_noWrap (a := AccountView.dataPtr mkt) (b := MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    omega
  have hEqS : t15.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
    hT15Mem _ hStAddr
  rw [← hEqS]
  by_cases hm4 : (mode == 4) = true
  · replace k := ite_true_exec hm4 k
    unfold Program.tradeNettedCore at k
    obtain ⟨_, u1, hu1, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hu1).2; subst u1
    obtain ⟨_, u2, hu2, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU8_ok_pure hu2).2; subst u2
    obtain ⟨qN, u3, hu3, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hu3).2; subst u3
    obtain ⟨_, u4, hu4, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hu4).2; subst u4
    obtain ⟨_, u5, hu5, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hu5).2; subst u5
    obtain ⟨_, u6, hu6, k⟩ := bind_ok_elim k; have ⟨hqPosB, _⟩ := UserSecurity.require_ok_elim hu6; subst u6
    have hqPos : 0 < qN.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hqPosB)
    obtain ⟨mid, u7, hu7, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hu7).2; subst u7
    obtain ⟨cB, u8, hu8, k⟩ := bind_ok_elim k
    have ⟨_, _, hSp8n, hD8n, hM8n⟩ := (cfs_legCloseCapU64 (R := fun _ => False) _ _ _ _).2 t15 cB u8 (by omega) hT15Hi hu8
    obtain ⟨cS, u9, hu9, k⟩ := bind_ok_elim k
    have ⟨_, _, hSp9n, hD9n, hM9n⟩ := (cfs_legCloseCapU64 (R := fun _ => False) _ _ _ _).2 u8 cS u9 (by omega) (Nat.le_trans hSp8n hT15Hi) hu9
    obtain ⟨subArgs, u10, hu10, k⟩ := bind_ok_elim k
    have ⟨_, _, hSp10n, hD10n, hM10n⟩ := (cfs_stackAlloc (R := fun _ => False) 40).2 u9 subArgs u10 (by omega) (Nat.le_trans hSp9n (Nat.le_trans hSp8n hT15Hi)) hu10
    have hSaLo : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by unfold stackAlloc rawStackAlloc at hu10; cases hu10; rw [u64_sub_toNat_noWrap (by omega)]; have := Nat.le_trans hSp9n (Nat.le_trans hSp8n hT15Hi); omega
    obtain ⟨_, u11, hu11, k⟩ := bind_ok_elim k; have ⟨_, _, hSp11n, _, hM11n⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := _) (by omega)).2 u10 () u11 (by omega) (Nat.le_trans hSp10n (Nat.le_trans hSp9n (Nat.le_trans hSp8n hT15Hi))) hu11
    obtain ⟨_, u12, hu12, k⟩ := bind_ok_elim k; have ⟨_, _, hSp12n, _, hM12n⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := _) (by have : (24 : UInt64).toNat = 24 := rfl; omega)).2 u11 () u12 (by omega) (Nat.le_trans hSp11n (Nat.le_trans hSp10n (Nat.le_trans hSp9n (Nat.le_trans hSp8n hT15Hi)))) hu12
    obtain ⟨_, u13, hu13, k⟩ := bind_ok_elim k; have ⟨_, _, hSp13n, _, hM13n⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := _) (by have : (32 : UInt64).toNat = 32 := rfl; omega)).2 u12 () u13 (by omega) (Nat.le_trans hSp12n (Nat.le_trans hSp11n (Nat.le_trans hSp10n (Nat.le_trans hSp9n (Nat.le_trans hSp8n hT15Hi))))) hu13
    have hU13Hi : u13.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp13n (Nat.le_trans hSp12n (Nat.le_trans hSp11n (Nat.le_trans hSp10n (Nat.le_trans hSp9n (Nat.le_trans hSp8n hT15Hi)))))
    have hU13Lo : 200 ≤ u13.stackSp.toNat := by
      have : u13.stackSp = u10.stackSp := by rw [UserSecurity.storeU64_ok_pure hu13, UserSecurity.storeU64_ok_pure hu12, UserSecurity.storeU64_ok_pure hu11]; rfl
      rw [this]; omega
    have hU13Mem : u13.readU8 (AccountView.dataPtr mkt + MktOff.status) = t15.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
      (hM13n _ hStAddr id).trans ((hM12n _ hStAddr id).trans ((hM11n _ hStAddr id).trans
        ((hM10n _ hStAddr id).trans ((hM9n _ hStAddr id).trans (hM8n _ hStAddr id)))))
    rw [← hU13Mem]
    let minCS := if cB < cS then cB else cS
    let cBoth := if qN < minCS then qN else minCS
    by_cases hCB : cBoth > 0
    · replace k := ite_true_exec hCB k
      obtain ⟨_, w1, hw1, k⟩ := bind_ok_elim k; have ⟨_, _, hSw1, _, hMw1⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := 1) (by have : (8 : UInt64).toNat = 8 := rfl; omega)).2 u13 () w1 (by omega) hU13Hi hw1
      obtain ⟨_, w2, hw2, k⟩ := bind_ok_elim k; have ⟨_, _, hSw2, _, hMw2⟩ := (cfs_storeU8_stack (R := fun _ => False) (v := _) (by have : (9 : UInt64).toNat = 9 := rfl; omega)).2 w1 () w2 (by omega) (Nat.le_trans hSw1 hU13Hi) hw2
      obtain ⟨_, w3, hw3, k⟩ := bind_ok_elim k; have ⟨_, _, _, _, hMw3⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := cBoth) (by have : (16 : UInt64).toNat = 16 := rfl; omega)).2 w2 () w3 (by omega) (Nat.le_trans hSw2 (Nat.le_trans hSw1 hU13Hi)) hw3
      obtain ⟨_, _, hTC, _⟩ := bind_ok_elim k
      have hSt := tradeCore_requires_status_active_or_winddown hTC
      have hEqW : w3.readU8 (AccountView.dataPtr mkt + MktOff.status) = u13.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
        (hMw3 _ hStAddr id).trans ((hMw2 _ hStAddr id).trans (hMw1 _ hStAddr id))
      rwa [hEqW] at hSt
    · replace k := ite_false_exec hCB k
      have hCB0 : cBoth = 0 := UserSecurity.u64_eq_of_toNat (by
        have : ¬ (0 < cBoth.toNat) := fun h => hCB (UInt64.lt_iff_toNat_lt.mpr h); omega)
      have hRem1Pos : qN - cBoth > 0 := by rw [hCB0, UInt64.sub_zero]; exact UInt64.lt_iff_toNat_lt.mpr hqPos
      replace k := ite_true_exec hRem1Pos k
      obtain ⟨remS, v1, hv1, k⟩ := bind_ok_elim k
      have ⟨_, _, hSpV1, hDV1, hMV1⟩ := (cfs_legCloseCapU64 (R := fun _ => False) _ _ _ _).2 u13 remS v1 (by omega) hU13Hi hv1
      obtain ⟨remB, v2, hv2, k⟩ := bind_ok_elim k
      have ⟨_, _, hSpV2, hDV2, hMV2⟩ := (cfs_legCloseCapU64 (R := fun _ => False) _ _ _ _).2 v1 remB v2 (by omega) (Nat.le_trans hSpV1 hU13Hi) hv2
      have hV2Hi : v2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSpV2 (Nat.le_trans hSpV1 hU13Hi)
      have hV2Eq : v2.readU8 (AccountView.dataPtr mkt + MktOff.status) = u13.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
        (hMV2 _ hStAddr id).trans (hMV1 _ hStAddr id)
      rw [← hV2Eq]
      by_cases hRS : remS > 0
      · replace k := ite_true_exec hRS k
        obtain ⟨_, w1, hw1, k⟩ := bind_ok_elim k; have ⟨_, _, hSw1, _, hMw1⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := 2) (by have : (8 : UInt64).toNat = 8 := rfl; omega)).2 v2 () w1 (by omega) hV2Hi hw1
        obtain ⟨_, w2, hw2, k⟩ := bind_ok_elim k; have ⟨_, _, _, _, hMw2⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := _) (by have : (16 : UInt64).toNat = 16 := rfl; omega)).2 w1 () w2 (by omega) (Nat.le_trans hSw1 hV2Hi) hw2
        obtain ⟨_, _, hTC, _⟩ := bind_ok_elim k
        have hSt := tradeCore_requires_status_active_or_winddown hTC
        have hEqW : w2.readU8 (AccountView.dataPtr mkt + MktOff.status) = v2.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
          (hMw2 _ hStAddr id).trans (hMw1 _ hStAddr id)
        rwa [hEqW] at hSt
      · replace k := ite_false_exec hRS k
        by_cases hRB : remB > 0
        · replace k := ite_true_exec hRB k
          obtain ⟨_, w1, hw1, k⟩ := bind_ok_elim k; have ⟨_, _, hSw1, _, hMw1⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := 3) (by have : (8 : UInt64).toNat = 8 := rfl; omega)).2 v2 () w1 (by omega) hV2Hi hw1
          obtain ⟨_, w2, hw2, k⟩ := bind_ok_elim k; have ⟨_, _, _, _, hMw2⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := _) (by have : (16 : UInt64).toNat = 16 := rfl; omega)).2 w1 () w2 (by omega) (Nat.le_trans hSw1 hV2Hi) hw2
          obtain ⟨_, _, hTC, _⟩ := bind_ok_elim k
          have hSt := tradeCore_requires_status_active_or_winddown hTC
          have hEqW : w2.readU8 (AccountView.dataPtr mkt + MktOff.status) = v2.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
            (hMw2 _ hStAddr id).trans (hMw1 _ hStAddr id)
          rwa [hEqW] at hSt
        · replace k := ite_false_exec hRB k
          replace k := ite_true_exec hRem1Pos k
          obtain ⟨_, w1, hw1, k⟩ := bind_ok_elim k; have ⟨_, _, hSw1, _, hMw1⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := 0) (by have : (8 : UInt64).toNat = 8 := rfl; omega)).2 v2 () w1 (by omega) hV2Hi hw1
          obtain ⟨_, w2, hw2, k⟩ := bind_ok_elim k; have ⟨_, _, _, _, hMw2⟩ := (cfs_storeU64_stack (R := fun _ => False) (v := _) (by have : (16 : UInt64).toNat = 16 := rfl; omega)).2 w1 () w2 (by omega) (Nat.le_trans hSw1 hV2Hi) hw2
          have hSt := tradeCore_requires_status_active_or_winddown k
          have hEqW : w2.readU8 (AccountView.dataPtr mkt + MktOff.status) = v2.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
            (hMw2 _ hStAddr id).trans (hMw1 _ hStAddr id)
          rwa [hEqW] at hSt
  · replace k := ite_false_exec hm4 k
    exact tradeCore_requires_status_active_or_winddown k

/-- Exact locked-MM conservation + other-legs byte-identity across `U4U6Compiled.liqFeeDebitBlock`
    (lines 1897–1910 of `Program.handleLiquidate`). -/
private theorem liqFeeDebitBlock_lock_balance_and_otherLegs
    {dex mkt pfl liqTok mint vaultPda tokProg : AccountView}
    {slotIdx freeCap legLock liqFee : UInt64} {s sRef sPreFee sPostFee : SvmState}
    (hL : UserSecurity.ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl))
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hTokId : UserSecurity.readPubkey s (AccountView.keyPtr tokProg) = UserSecurity.splTokenProgId)
    (hLtNeVp : UserSecurity.readPubkey s (AccountView.keyPtr liqTok) ≠ UserSecurity.readPubkey s (AccountView.keyPtr vaultPda))
    (hRefCpi : sRef.cpiHandler = s.cpiHandler)
    (hRefOut : ∀ a : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a → sRef.mem a = s.mem a)
    (hUPre : UserSecurity.AccMemUnchanged sRef sPreFee)
    (hSpPreLo : 2000 ≤ sPreFee.stackSp.toNat) (hSpPreHi : sPreFee.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat)
    (hLL : legLock = sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm))
    (hFeeLeAv : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (hTpBuf : UserSecurity.ValidAccBuf tokProg 0)
    (hTpD : UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size)
    (hTpM : UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr mkt) MktOff.size)
    (hTpP : UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr pfl) PflOff.size)
    (hSplLaw : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler)
    (hTokDisj : liqFee > 0 → UserSecurity.Op12TokDisj dex mkt pfl vaultPda liqTok)
    (hFeeBlk : U4U6Compiled.liqFeeDebitBlock dex pfl liqTok mint vaultPda tokProg slotIdx freeCap legLock liqFee sPreFee = .ok () sPostFee) :
    let fData := AccountView.dataPtr pfl
    let lp := Program.legPtrAt fData slotIdx
    1400 ≤ sPostFee.stackSp.toNat ∧ sPostFee.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    (sPostFee.readU64 (lp + LegOff.lockedMm)).toNat + (sRef.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (sRef.readU64 (lp + LegOff.lockedMm)).toNat + (sPostFee.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
    (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
      sPostFee.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
        sRef.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a →
      ¬ UserSecurity.inSpan fData PflOff.size a →
      (liqFee > 0 → ¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE a ∧
                    ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok) UserSecurity.SPL_TOKEN_SIZE a) →
      sPostFee.mem a = s.mem a) := by
  have hAccEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  have hSMHiEq : UserSecurity.STACK_MEM_HI.toNat = STACK_MEM_HI.toNat := rfl
  have hSpNot : ∀ {b1 l1 b2 l2 a : UInt64}, UserSecurity.spansDisjoint b1 l1 b2 l2 →
      UserSecurity.inSpan b1 l1 a → ¬ UserSecurity.inSpan b2 l2 a := fun hd h1 h2 => by
    unfold UserSecurity.inSpan at h1 h2; rcases hd with d | d <;> omega
  let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  have hPLo' : ACC_MEM_LO.toNat ≤ fData.toNat := by have := hL.pLo; change UserSecurity.ACC_MEM_LO.toNat ≤ fData.toNat at this; omega
  have hPHi' : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hL.pHi
  have hLb : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hPHi' hSlotLt
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hTLk16 : PflOff.totalLockedMm.toNat = 16 := rfl
  have hCap88 : PflOff.capital.toNat = 88 := rfl
  have hL96 : LegOff.lockedMm.toNat = 96 := rfl
  have h16 := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by omega)
  have h88 := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by omega)
  have h96 := u64_add_toNat_noWrap (a := lp) (b := LegOff.lockedMm) (by omega)
  unfold U4U6Compiled.liqFeeDebitBlock at hFeeBlk
  by_cases hPos : liqFee > 0
  · replace hFeeBlk := ite_true_exec hPos hFeeBlk
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    have hFfLeLiq : feeFree.toNat ≤ liqFee.toNat := by
      dsimp only [feeFree]; by_cases hlt : liqFee < freeCap
      · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hlt, ↓reduceIte]; exact Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
    have hFlLeLk : feeLock.toNat ≤ legLock.toNat := by
      have hFlN := UserSecurity.u64_sub_toNat_noWrap' liqFee feeFree hFfLeLiq
      change (liqFee - feeFree).toNat ≤ legLock.toNat; rw [hFlN]; dsimp only [feeFree]
      by_cases hlt : liqFee < freeCap
      · have := UInt64.lt_iff_toNat_lt.mp hlt; simp only [hlt, ↓reduceIte]; omega
      · have : freeCap.toNat ≤ liqFee.toNat := Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
        simp only [hlt, ↓reduceIte]; omega
    have hAfterP2 : ∀ (p2 : SvmState),
        p2.stackSp = sPreFee.stackSp → p2.cpiHandler = sPreFee.cpiHandler →
        (p2.readU64 (lp + LegOff.lockedMm)).toNat + (sRef.readU64 (fData + PflOff.totalLockedMm)).toNat =
          (sRef.readU64 (lp + LegOff.lockedMm)).toNat + (p2.readU64 (fData + PflOff.totalLockedMm)).toNat →
        (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
          p2.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
            sRef.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) →
        (∀ a : UInt64, ¬ UserSecurity.inSpan fData PflOff.size a → p2.mem a = sPreFee.mem a) →
        (do
          Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
          Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
          let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          LeanSVM.CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
            TAG_DEX_VAULT (AccountView.keyPtr dex) bump) p2 = .ok () sPostFee →
        1400 ≤ sPostFee.stackSp.toNat ∧ sPostFee.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        (sPostFee.readU64 (lp + LegOff.lockedMm)).toNat + (sRef.readU64 (fData + PflOff.totalLockedMm)).toNat =
          (sRef.readU64 (lp + LegOff.lockedMm)).toNat + (sPostFee.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
        (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
          sPostFee.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
            sRef.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a →
          ¬ UserSecurity.inSpan fData PflOff.size a →
          (liqFee > 0 → ¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE a ∧
                        ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok) UserSecurity.SPL_TOKEN_SIZE a) →
          sPostFee.mem a = s.mem a) := by
      intro p2 hSpP2 hCpiP2 hBalP2 hOthP2 hOutP2 kp2
      obtain ⟨_, q1, hq1, kq1⟩ := bind_ok_elim kp2; have hsq1 := (UserSecurity.subU64At_ok_pure hq1).2
      obtain ⟨_, q2, hq2, kq2⟩ := bind_ok_elim kq1; have hsq2 := (UserSecurity.subU64At_ok_pure hq2).2
      obtain ⟨dec, q3, hq3, kq3⟩ := bind_ok_elim kq2; have _ := (UserSecurity.loadU8_ok_pure hq3).2; subst q3
      obtain ⟨bump, q4, hq4, kq4⟩ := bind_ok_elim kq3; have _ := (UserSecurity.loadU8_ok_pure hq4).2; subst q4
      have hQ2Out : ∀ a : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a →
          ¬ UserSecurity.inSpan fData PflOff.size a → q2.mem a = s.mem a := fun a haLo hND hNM hNP => by
        rw [hsq2, UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.vaultBalance) (by decide) hND,
            hsq1, UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.totalCapital) (by decide) hND,
            hOutP2 a hNP, hUPre.memAbove a haLo, hRefOut a haLo hND hNM hNP]
      have hTokQ2 : UserSecurity.readPubkey q2 (AccountView.keyPtr tokProg) = UserSecurity.splTokenProgId := by
        rw [← hTokId]; have hTpK := UserSecurity.validAccBuf_keyPtr hTpBuf
        have h32 : (32 : UInt64).toNat = 32 := rfl
        apply UserSecurity.readPubkey_eq_of_mem_span_pure q2 s _ (by have := hTpBuf.2; omega)
        intro a h1 h2; have hInT : UserSecurity.inSpan (AccountView.keyPtr tokProg) 32 a := ⟨by omega, by omega⟩
        exact hQ2Out a (by have := hTpBuf.1; omega) (hSpNot hTpD hInT) (hSpNot hTpM hInT) (hSpNot hTpP hInT)
      have hCpiQ2 : q2.cpiHandler = s.cpiHandler := by rw [hsq2, hsq1]; exact hCpiP2.trans (hUPre.cpiEq.trans hRefCpi)
      have hVpNeLt : vaultPda ≠ liqTok := fun heq => hLtNeVp (by rw [heq])
      have ⟨_, _, _, _, hSpPostHi, hSpPostLo, hNeSpl, _⟩ :=
        hSplLaw.2 tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump q2 sPostFee hCpiQ2 hTokQ2 kq4
      have ⟨_, _, hSplMem⟩ := hNeSpl hVpNeLt
      have ⟨hVBuf, hLtBuf, _, _, _, _, hPV, hPLt⟩ := hTokDisj hPos
      have hVD := UserSecurity.validAccBuf_dataPtr hVBuf; have hLtD := UserSecurity.validAccBuf_dataPtr hLtBuf
      have hSpQ2 : q2.stackSp = sPreFee.stackSp := by rw [hsq2, hsq1]; exact hSpP2
      have hPostP : ∀ a : UInt64, UserSecurity.inSpan fData PflOff.size a → sPostFee.mem a = p2.mem a := fun a ha => by
        rw [hSplMem a (by unfold UserSecurity.inSpan at ha; have := hL.pLo; omega)
              (fun hin => hSpNot hPV ha (UserSecurity.inSpan_sub_offset hVD.2.2 (by decide) hin))
              (fun hin => hSpNot hPLt ha (UserSecurity.inSpan_sub_offset hLtD.2.2 (by decide) hin)),
            hsq2, UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.vaultBalance) (by decide) (hSpNot hL.dp.symm ha),
            hsq1, UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.totalCapital) (by decide) (hSpNot hL.dp.symm ha)]
      have hTEq : sPostFee.readU64 (fData + PflOff.totalLockedMm) = p2.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (by rw [h16]; have := hL.pHi; omega) fun x hx =>
          hPostP x (by unfold inSpan at hx; unfold UserSecurity.inSpan; rw [h16] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hLEq : sPostFee.readU64 (lp + LegOff.lockedMm) = p2.readU64 (lp + LegOff.lockedMm) :=
        readU64_eq_of_memEqRange (by rw [h96]; have := hL.pHi; omega) fun x hx =>
          hPostP x (by unfold inSpan at hx; unfold UserSecurity.inSpan; rw [h96] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
      refine ⟨by rw [hSpQ2] at hSpPostLo; omega, by rw [← hSMHiEq]; exact Nat.le_trans hSpPostHi (by rw [hSpQ2]; exact hSpPreHi),
        by rw [hTEq, hLEq]; exact hBalP2, fun j hj hne off hoff => ?_, fun a haLo hND hNM hNP hNT => ?_⟩
      · have ⟨_, _, hInP⟩ := other_leg_not_in_hdr_or_leg hL.pHi hSlotLt hj hne hoff
        exact (hPostP _ hInP).trans (hOthP2 j hj hne off hoff)
      · have ⟨hNV, hNLt⟩ := hNT hPos
        rw [hSplMem a (by omega)
              (fun hin => hNV (UserSecurity.inSpan_sub_offset hVD.2.2 (by decide) hin))
              (fun hin => hNLt (UserSecurity.inSpan_sub_offset hLtD.2.2 (by decide) hin))]
        exact hQ2Out a (by omega) hND hNM hNP
    have hAfterP1 : ∀ (p1 : SvmState),
        p1.stackSp = sPreFee.stackSp → p1.cpiHandler = sPreFee.cpiHandler →
        p1.readU64 (fData + PflOff.totalLockedMm) = sRef.readU64 (fData + PflOff.totalLockedMm) →
        p1.readU64 (lp + LegOff.lockedMm) = sRef.readU64 (lp + LegOff.lockedMm) →
        (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
          p1.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
            sRef.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) →
        (∀ a : UInt64, ¬ UserSecurity.inSpan fData PflOff.size a → p1.mem a = sPreFee.mem a) →
        (do
          if feeLock > 0 then
            storeU64 lp LegOff.lockedMm (legLock - feeLock)
            Program.subU64At fData PflOff.totalLockedMm feeLock
          Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
          Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
          let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          LeanSVM.CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
            TAG_DEX_VAULT (AccountView.keyPtr dex) bump) p1 = .ok () sPostFee →
        1400 ≤ sPostFee.stackSp.toNat ∧ sPostFee.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        (sPostFee.readU64 (lp + LegOff.lockedMm)).toNat + (sRef.readU64 (fData + PflOff.totalLockedMm)).toNat =
          (sRef.readU64 (lp + LegOff.lockedMm)).toNat + (sPostFee.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
        (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
          sPostFee.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
            sRef.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a →
          ¬ UserSecurity.inSpan fData PflOff.size a →
          (liqFee > 0 → ¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE a ∧
                        ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok) UserSecurity.SPL_TOKEN_SIZE a) →
          sPostFee.mem a = s.mem a) := by
      intro p1 hSpP1 hCpiP1 hTP1 hLP1 hOthP1 hOutP1 kp1
      by_cases hfl : feeLock > 0
      · replace kp1 := ite_true_exec hfl kp1
        obtain ⟨_, pa, hpa, kpa⟩ := bind_ok_elim kp1; have hspa := UserSecurity.storeU64_ok_pure hpa
        obtain ⟨_, p2, hp2, kp2⟩ := bind_ok_elim kpa; have ⟨hleT, hsp2⟩ := UserSecurity.subU64At_ok_pure hp2
        have hTPa : pa.readU64 (fData + PflOff.totalLockedMm) = sRef.readU64 (fData + PflOff.totalLockedMm) := by
          rw [hspa, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h96]; have := hL.pHi; omega) (by rw [h16]; have := hL.pHi; omega) (Or.inr (by omega)), hTP1]
        have hTP2 : (p2.readU64 (fData + PflOff.totalLockedMm)).toNat = (sRef.readU64 (fData + PflOff.totalLockedMm)).toNat - feeLock.toNat := by
          rw [hsp2, UserSecurity.readU64_writeU64_same_pure, UserSecurity.u64_sub_toNat_noWrap' _ _ hleT, hTPa]
        have hLP2 : (p2.readU64 (lp + LegOff.lockedMm)).toNat = (sRef.readU64 (lp + LegOff.lockedMm)).toNat - feeLock.toNat := by
          rw [hsp2, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h16]; omega) (by rw [h96]; omega) (Or.inl (by omega)),
              hspa, UserSecurity.readU64_writeU64_same_pure, UserSecurity.u64_sub_toNat_noWrap' _ _ hFlLeLk, hLL]
        rw [hTPa] at hleT
        have hFlLeLk' : feeLock.toNat ≤ (sRef.readU64 (lp + LegOff.lockedMm)).toNat := by rwa [← hLL]
        exact hAfterP2 p2 (by rw [hsp2, hspa]; exact hSpP1) (by rw [hsp2, hspa]; exact hCpiP1)
          (by rw [hTP2, hLP2]; omega)
          (fun j hj hne off hoff => by
            have ⟨hNH, hNL, _⟩ := other_leg_not_in_hdr_or_leg hPHi' hSlotLt hj hne hoff
            rw [hsp2, UserSecurity.mem_writeU64_outside_pure pa _ _ _ (by rw [h16]; omega) (fun ⟨h1, h2⟩ => hNH ⟨by rw [h16] at h1; omega, by rw [h16] at h2; omega⟩),
                hspa, UserSecurity.mem_writeU64_outside_pure p1 _ _ _ (by rw [h96]; omega) (fun ⟨h1, h2⟩ => hNL ⟨by dsimp only [lp] at h96; rw [h96] at h1; omega, by dsimp only [lp] at h96; rw [h96] at h2; omega⟩),
                hOthP1 j hj hne off hoff])
          (fun a hna => by
            rw [hsp2, UserSecurity.mem_writeU64_of_not_inSpan_base hPHi' (by decide) hna,
                hspa, UserSecurity.mem_writeU64_outside_pure p1 _ a _ (by rw [h96]; omega) (fun ⟨h1, h2⟩ => hna ⟨by omega, by omega⟩), hOutP1 a hna])
          kp2
      · replace kp1 := ite_false_exec hfl kp1
        exact hAfterP2 p1 hSpP1 hCpiP1 (by rw [hTP1, hLP1]) hOthP1 hOutP1 kp1
    have hPreT : sPreFee.readU64 (fData + PflOff.totalLockedMm) = sRef.readU64 (fData + PflOff.totalLockedMm) :=
      hUPre.readU64_eq _ (by rw [h16]; omega) (by rw [h16]; omega)
    have hPreL : sPreFee.readU64 (lp + LegOff.lockedMm) = sRef.readU64 (lp + LegOff.lockedMm) :=
      hUPre.readU64_eq _ (by rw [h96]; omega) (by rw [h96]; omega)
    have hPreOth : ∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
        sPreFee.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
          sRef.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) := fun j hj hne off hoff => by
      have ⟨_, _, hInP⟩ := other_leg_not_in_hdr_or_leg hPHi' hSlotLt hj hne hoff
      exact hUPre.memAbove _ (by unfold inSpanNat at hInP; omega)
    by_cases hff : feeFree > 0
    · replace hFeeBlk := ite_true_exec hff hFeeBlk
      obtain ⟨_, p1, hp1, kp1⟩ := bind_ok_elim hFeeBlk; have hsp1 := UserSecurity.storeU64_ok_pure hp1
      have h88' : (AccountView.dataPtr pfl + PflOff.capital).toNat = (AccountView.dataPtr pfl).toNat + 88 := h88
      have h16' : (AccountView.dataPtr pfl + PflOff.totalLockedMm).toNat = (AccountView.dataPtr pfl).toNat + 16 := h16
      have hLb' : (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx).toNat = (AccountView.dataPtr pfl).toNat + 144 + slotIdx.toNat * 104 := hLb
      have h96' : (lp + LegOff.lockedMm).toNat = (AccountView.dataPtr pfl).toNat + 144 + slotIdx.toNat * 104 + 96 := by rw [h96, hLb]; rfl
      exact hAfterP1 p1 (by rw [hsp1]; rfl) (by rw [hsp1]; rfl)
        (by rw [hsp1, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h88']; omega) (by rw [h16']; omega) (Or.inr (by omega)), hPreT])
        (by rw [hsp1, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h88']; omega) (by rw [h96']; omega) (Or.inl (by omega)), hPreL])
        (fun j hj hne off hoff => by
          have ⟨hNH, _, _⟩ := other_leg_not_in_hdr_or_leg hPHi' hSlotLt hj hne hoff
          rw [hsp1, UserSecurity.mem_writeU64_outside_pure sPreFee _ _ _ (by rw [h88]; omega) (fun ⟨h1, h2⟩ => hNH ⟨by rw [h88] at h1; omega, by rw [h88] at h2; omega⟩), hPreOth j hj hne off hoff])
        (fun a hna => by rw [hsp1]; exact UserSecurity.mem_writeU64_of_not_inSpan_base hPHi' (by decide) hna)
        kp1
    · replace hFeeBlk := ite_false_exec hff hFeeBlk
      exact hAfterP1 sPreFee rfl rfl hPreT hPreL hPreOth (fun _ _ => rfl) hFeeBlk
  · replace hFeeBlk := ite_false_exec hPos hFeeBlk; cases hFeeBlk
    refine ⟨by omega, by rw [← hSMHiEq]; exact hSpPreHi, ?_, fun j hj hne off hoff => ?_, fun a haLo hND hNM hNP _ => ?_⟩
    · rw [hUPre.readU64_eq _ (by rw [h96]; omega) (by rw [h96]; omega),
          hUPre.readU64_eq _ (by rw [h16]; omega) (by rw [h16]; omega)]
    · have ⟨_, _, hInP⟩ := other_leg_not_in_hdr_or_leg hPHi' hSlotLt hj hne hoff
      have hInP' : inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + UInt64.ofNat off) := hInP
      exact hUPre.memAbove _ (by unfold inSpanNat at hInP'; have := hL.pLo; omega)
    · exact (hUPre.memAbove a (by omega)).trans (hRefOut a (by omega) hND hNM hNP)

/-- Helper: victim leg lock balance + other-legs byte-identity across the shared post-branch tail
    of `Program.handleLiquidate` (lines 1981–1987). -/
private theorem op12_victim_tail_lock_balance_and_otherLegs
    {mData fData slotIdx mid remRaw rawClose liqFee shortfall curSlot : UInt64} {mode : UInt8} {st s' : SvmState}
    (_hMLo : ACC_MEM_LO.toNat ≤ mData.toNat) (hMHi : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hPLo : ACC_MEM_LO.toNat ≤ fData.toNat) (hPHi : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hMP : UserSecurity.spansDisjoint mData MktOff.size fData PflOff.size)
    (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (hSpLo : 64 ≤ st.stackSp.toNat) (hSpHi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTail : (do
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then
        storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT
        Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fData slotIdx curSlot
      Program.freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) st = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    (s'.readU64 (lp + LegOff.lockedMm)).toNat + (st.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (st.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
    (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
      s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
        st.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLb : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hPHi hSl
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hTLk16 : PflOff.totalLockedMm.toNat = 16 := rfl
  have hL96 : LegOff.lockedMm.toNat = 96 := rfl
  have hRb48 : LegOff.rawBasis.toNat = 48 := rfl
  have hSd1 : LegOff.side.toNat = 1 := rfl
  have h16 := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by omega)
  have h96 := u64_add_toNat_noWrap (a := lp) (b := LegOff.lockedMm) (by omega)
  have h48 := u64_add_toNat_noWrap (a := lp) (b := LegOff.rawBasis) (by omega)
  have h1l := u64_add_toNat_noWrap (a := lp) (b := LegOff.side) (by omega)
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim hTail; have hs1 := UserSecurity.storeU64_ok_pure h1
  have hJoin : ∀ (s2 : SvmState), s2.stackSp = st.stackSp →
      s2.readU64 (fData + PflOff.totalLockedMm) = st.readU64 (fData + PflOff.totalLockedMm) →
      s2.readU64 (lp + LegOff.lockedMm) = st.readU64 (lp + LegOff.lockedMm) →
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
        s2.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
          st.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) →
      (do
        Program.syncLegMargins mData fData slotIdx curSlot
        Program.freeLegIfEmpty fData slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) s2 = .ok () s' →
      (s'.readU64 (lp + LegOff.lockedMm)).toNat + (st.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (st.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
        s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
          st.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) := by
    intro s2 hSp2 hT2 hL2 hO2 k2
    obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2
    obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3
    unfold log64 at k4; cases k4
    have hBal3 := syncLegMargins_lock_balance hPLo hPHi hSl (by rw [hSp2]; omega) (by rw [hSp2]; exact hSpHi) h3
    have hBal4 := freeLegIfEmpty_lock_balance hPHi hSl h4
    have hBal := lock_balance_trans hBal3 hBal4; rw [hT2, hL2] at hBal
    let R : UInt64 → Prop := fun x => inSpanNat fData PflOff.headerSize.toNat x ∨ inSpanNat lp PflOff.legStride.toNat x
    have ⟨_, _, hSp3Le, _, hM3⟩ := (cfs_syncLegMargins_hl (R := R) hPHi hSl (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)).2 s2 () s3 (by rw [hSp2]; omega) (by rw [hSp2]; exact hSpHi) h3
    have ⟨_, _, _, _, hM4⟩ := (cfs_freeLegIfEmpty_hl (R := R) hPHi hSl (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)).2 s3 () s4 (Nat.zero_le _) (Nat.le_trans hSp3Le (by rw [hSp2]; exact hSpHi)) h4
    refine ⟨hBal, fun j hj hne off hoff => ?_⟩
    have ⟨hNH, hNL, hInP⟩ := other_leg_not_in_hdr_or_leg hPHi hSl hj hne hoff
    have hLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off).toNat := by
      unfold inSpanNat at hInP; omega
    exact (hM4 _ hLo (fun h => h.elim hNH hNL)).trans ((hM3 _ hLo (fun h => h.elim hNH hNL)).trans (hO2 j hj hne off hoff))
  have hT1 : s1.readU64 (fData + PflOff.totalLockedMm) = st.readU64 (fData + PflOff.totalLockedMm) := by
    rw [hs1]; exact UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by dsimp only [lp] at h48 hLb ⊢; rw [h48]; omega) (by rw [h16]; omega) (Or.inr (by dsimp only [lp] at h48 hLb ⊢; omega))
  have hL1 : s1.readU64 (lp + LegOff.lockedMm) = st.readU64 (lp + LegOff.lockedMm) := by
    rw [hs1]; exact UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by dsimp only [lp] at h48 hLb ⊢; rw [h48]; omega) (by rw [h96]; omega) (Or.inl (by dsimp only [lp] at h48 h96 hLb ⊢; omega))
  have hO1 : ∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
      s1.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
        st.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) := fun j hj hne off hoff => by
    have ⟨_, hNL, _⟩ := other_leg_not_in_hdr_or_leg hPHi hSl hj hne hoff
    rw [hs1]; exact UserSecurity.mem_writeU64_outside_pure st _ _ _ (by dsimp only [lp] at h48 hLb ⊢; rw [h48]; omega) (fun ⟨ha, hb⟩ => hNL ⟨by dsimp only [lp] at h48 hLb ⊢; rw [h48] at ha; omega, by dsimp only [lp] at h48 hLb ⊢; rw [h48] at hb; omega⟩)
  by_cases hRem0 : (remRaw == 0) = true
  · replace k := ite_true_exec hRem0 k
    obtain ⟨_, s1a, h1a, k⟩ := bind_ok_elim k; have hs1a := UserSecurity.storeU8_ok_pure h1a
    obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have hs2 := (UserSecurity.subU64At_ok_pure h2).2
    have hMP' : ∀ a : UInt64, UserSecurity.inSpan fData PflOff.size a → ¬ UserSecurity.inSpan mData MktOff.size a := fun a ha hm => by
      unfold UserSecurity.inSpan at ha hm; rcases hMP with d | d <;> omega
    have hS2P : ∀ a : UInt64, UserSecurity.inSpan fData PflOff.size a → s2.mem a = s1a.mem a := fun a ha => by
      rw [hs2]; exact UserSecurity.mem_writeU64_of_not_inSpan_base hMHi (off := MktOff.activeLegs) (by decide) (hMP' a ha)
    refine hJoin s2 (by rw [hs2, hs1a, hs1]; rfl) ?_ ?_ (fun j hj hne off hoff => ?_) k
    · exact (readU64_eq_of_memEqRange (by rw [h16]; omega) fun x hx => hS2P x (by unfold inSpan at hx; unfold UserSecurity.inSpan; rw [h16] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)).trans
        (by rw [hs1a, readU64_writeU8_disjoint _ _ _ _ (by rw [h16]; omega) (Or.inr (by dsimp only [lp] at h1l hLb ⊢; omega)), hT1])
    · exact (readU64_eq_of_memEqRange (by rw [h96]; omega) fun x hx => hS2P x (by unfold inSpan at hx; unfold UserSecurity.inSpan; rw [h96] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)).trans
        (by rw [hs1a, readU64_writeU8_disjoint _ _ _ _ (by rw [h96]; omega) (Or.inl (by dsimp only [lp] at h1l h96 hLb ⊢; omega)), hL1])
    · have ⟨_, hNL, hInP⟩ := other_leg_not_in_hdr_or_leg hPHi hSl hj hne hoff
      rw [hS2P _ hInP, hs1a, UserSecurity.mem_writeU8_other s1 _ _ _ (fun heq => hNL ⟨by dsimp only [lp] at h1l hLb ⊢; rw [heq, h1l]; omega, by dsimp only [lp] at h1l hLb ⊢; rw [heq, h1l]; omega⟩), hO1 j hj hne off hoff]
  · replace k := ite_false_exec hRem0 k
    exact hJoin s1 (by rw [hs1]; rfl) hT1 hL1 hO1 k


/-- Helper factoring inline `if lf > 0 then ...; cont` into `U4U6Compiled.liqFeeDebitBlock` + `cont`. -/
private theorem peel_liqFee_inline' {dex pfl liqTok mint vaultPda tokProg : AccountView}
    {slotIdx freeCap legLock lf : UInt64} {cont : SolanaM Unit} {stPre s' : SvmState}
    (h : (do
      if lf > 0 then
        let feeFree := if lf < freeCap then lf else freeCap
        let feeLock := lf - feeFree
        if feeFree > 0 then storeU64 (AccountView.dataPtr pfl) PflOff.capital (freeCap - feeFree)
        if feeLock > 0 then
          storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
          Program.subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
        Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital lf
        Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance lf
        let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
        LeanSVM.CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda lf dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump
      cont) stPre = .ok () s') :
    ∃ stPost,
      U4U6Compiled.liqFeeDebitBlock dex pfl liqTok mint vaultPda tokProg slotIdx freeCap legLock lf stPre = .ok () stPost ∧
      cont stPost = .ok () s' := by
  have hBind : ∀ {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β} {s1 s2 s3 : SvmState},
      m s1 = .ok a s2 → f a s2 = .ok b s3 → (m >>= f) s1 = .ok b s3 := fun {α β m f a b s1 s2 s3} h1 h2 => by
    change (match m s1 with | .ok x st => f x st | .err e st => .err e st) = _; rw [h1]; exact h2
  have hT5 : ∀ (q0 : SvmState),
      (do Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital lf
          Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance lf
          let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          LeanSVM.CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda lf dec
            TAG_DEX_VAULT (AccountView.keyPtr dex) bump
          cont) q0 = .ok () s' →
      ∃ stPost,
        (do Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital lf
            Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance lf
            let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
            let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
            LeanSVM.CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda lf dec
              TAG_DEX_VAULT (AccountView.keyPtr dex) bump) q0 = .ok () stPost ∧
        cont stPost = .ok () s' := fun q0 hq => by
    obtain ⟨_, q1, hq1, kq⟩ := bind_ok_elim hq; obtain ⟨_, q2, hq2, kq⟩ := bind_ok_elim kq
    obtain ⟨_, q3, hq3, kq⟩ := bind_ok_elim kq; obtain ⟨_, q4, hq4, kq⟩ := bind_ok_elim kq
    obtain ⟨_, stPost, hTok, hRest⟩ := bind_ok_elim kq
    exact ⟨stPost, hBind hq1 (hBind hq2 (hBind hq3 (hBind hq4 hTok))), hRest⟩
  by_cases hPos : lf > 0
  · replace h := ite_true_exec hPos h
    unfold U4U6Compiled.liqFeeDebitBlock; simp only [hPos, ↓reduceIte]
    by_cases hff : (if lf < freeCap then lf else freeCap) > 0
    · replace h := ite_true_exec hff h; simp only [hff, ↓reduceIte]
      obtain ⟨_, q1, hq1, kq⟩ := bind_ok_elim h
      by_cases hfl : (lf - if lf < freeCap then lf else freeCap) > 0
      · replace kq := ite_true_exec hfl kq; simp only [hfl, ↓reduceIte]
        obtain ⟨_, q2, hq2, kq⟩ := bind_ok_elim kq; obtain ⟨_, q3, hq3, kq⟩ := bind_ok_elim kq
        obtain ⟨stPost, h5, hRest⟩ := hT5 q3 kq; exact ⟨stPost, hBind hq1 (hBind hq2 (hBind hq3 h5)), hRest⟩
      · replace kq := ite_false_exec hfl kq; simp only [hfl, ↓reduceIte]
        obtain ⟨stPost, h5, hRest⟩ := hT5 q1 kq; exact ⟨stPost, hBind hq1 h5, hRest⟩
    · replace h := ite_false_exec hff h; simp only [hff, ↓reduceIte]
      by_cases hfl : (lf - if lf < freeCap then lf else freeCap) > 0
      · replace h := ite_true_exec hfl h; simp only [hfl, ↓reduceIte]
        obtain ⟨_, q2, hq2, kq⟩ := bind_ok_elim h; obtain ⟨_, q3, hq3, kq⟩ := bind_ok_elim kq
        obtain ⟨stPost, h5, hRest⟩ := hT5 q3 kq; exact ⟨stPost, hBind hq2 (hBind hq3 h5), hRest⟩
      · replace h := ite_false_exec hfl h; simp only [hfl, ↓reduceIte]
        exact hT5 stPre h
  · replace h := ite_false_exec hPos h
    refine ⟨stPre, ?_, h⟩
    unfold U4U6Compiled.liqFeeDebitBlock; simp only [hPos, ↓reduceIte]; rfl

/-- Exact post-fee continuation of `Program.handleLiquidate` (lines 1917–1987). -/
private def op12PostFeeProg (n : UInt64) (dex mkt pfl tokProg : AccountView) (progId : Ptr)
    (mode side : UInt8) (mid slotIdx rawClose remRaw lf shortfall curSlot freshCtx : UInt64) : SolanaM Unit :=
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl; let lp := Program.legPtrAt fData slotIdx
  do
    if mode == 1 then
      SolanaM.require (shortfall == 0) PErr.insufficientMargin
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let liqPfl ← AccountView.nextCursor tokProg
      let liqOwner ← AccountView.nextCursor liqPfl
      Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
      Program.requireSigner liqOwner; Program.requireWritable liqPfl
      Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
      Program.checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO
      let lData := AccountView.dataPtr liqPfl
      Program.requireKeyEq (AccountView.keyPtr dex) (lData + PflOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
      let oiSide ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
      SolanaM.require (oiSide > 0) PErr.adlHaircutActive
      let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
      let liqLp := Program.legPtrAt lData liqSlot
      let liqSide ← loadU8 liqLp LegOff.side
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false false
      if liqSide == SIDE_FLAT then
        storeU8 liqLp LegOff.side side
        storeU64 liqLp LegOff.entryK (← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
        Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At liqLp LegOff.rawBasis rawClose
      Program.syncLegMargins mData lData liqSlot curSlot
      Program.requirePortfolioIm lData freshCtx curSlot
    else
      let oiL ← loadU64 mData MktOff.oiLong
      let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong
      let rS ← loadU64 mData MktOff.rawBasisShort
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide := if side == SIDE_LONG then oiL else oiS
      let rawSide := if side == SIDE_LONG then rL else rS
      let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
      let mut eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      if eff < minOi then
        let remOi := minOi - eff
        if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
          eff := minOi
      let oiL' := oiL - eff
      let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'
      storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'
      storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
      storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then
        storeU8 mData MktOff.deficitMode 0
    storeU64 lp LegOff.rawBasis remRaw
    if remRaw == 0 then
      storeU8 lp LegOff.side SIDE_FLAT
      Program.subU64At mData MktOff.activeLegs 1
    Program.syncLegMargins mData fData slotIdx curSlot
    Program.freeLegIfEmpty fData slotIdx
    log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose lf shortfall

private theorem op12_postFee_analysis
    {n : UInt64} {dex mkt pfl tokProg : AccountView} {progId : Ptr}
    {mode side : UInt8} {mid slotIdx rawClose remRaw lf shortfall curSlot freshCtx : UInt64}
    {stPost s' : SvmState}
    (hL : UserSecurity.ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl))
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hSpLo : 1400 ≤ stPost.stackSp.toNat) (hSpHi : stPost.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMode1Disj : mode = 1 → ∀ liqPfl : AccountView, AccountView.nextCursor tokProg stPost = .ok liqPfl stPost →
      (AccountView.dataPtr liqPfl).toNat + PflOff.size.toNat < 2 ^ 64 ∧
      UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr liqPfl) PflOff.size)
    (hRun : op12PostFeeProg n dex mkt pfl tokProg progId mode side mid slotIdx rawClose remRaw lf shortfall curSlot freshCtx stPost = .ok () s') :
    let fData := AccountView.dataPtr pfl
    let lp := Program.legPtrAt fData slotIdx
    ((s'.readU64 (lp + LegOff.lockedMm)).toNat + (stPost.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (stPost.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat) ∧
    (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
      s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
        stPost.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) ∧
    (mode = 1 → ∃ liqPfl liqOwner : AccountView,
      AccountView.nextCursor tokProg stPost = .ok liqPfl stPost ∧
      AccountView.nextCursor liqPfl stPost = .ok liqOwner stPost ∧
      stPost.mem (liqOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      LeanSVM.Verify.readPubkey stPost (AccountView.keyPtr liqOwner) =
        LeanSVM.Verify.readPubkey stPost (AccountView.dataPtr liqPfl + PflOff.owner)) := by
  have hAccEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl; let lp := Program.legPtrAt fData slotIdx
  have hdEq : dData.toNat = (AccountView.dataPtr dex).toNat := rfl
  have hmEq : mData.toNat = (AccountView.dataPtr mkt).toNat := rfl
  have hfEq : fData.toNat = (AccountView.dataPtr pfl).toNat := rfl
  have hPLo' : ACC_MEM_LO.toNat ≤ fData.toNat := by have := hL.pLo; change UserSecurity.ACC_MEM_LO.toNat ≤ fData.toNat at this; omega
  have hPHi' : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hL.pHi
  have hMLo' : ACC_MEM_LO.toNat ≤ mData.toNat := by have := hL.mLo; change UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat at this; omega
  have hMHi' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hL.mHi
  have hDHi' : dData.toNat + DexOff.size.toNat < 2 ^ 64 := hL.dHi
  have hLb : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hPHi' hSlotLt
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hTLk16 : PflOff.totalLockedMm.toNat = 16 := rfl; have hL96 : LegOff.lockedMm.toNat = 96 := rfl
  have h16 := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by omega)
  have h96 := u64_add_toNat_noWrap (a := lp) (b := LegOff.lockedMm) (by omega)
  have hPflNotDM : ∀ x : UInt64, inSpanNat fData PflOff.size.toNat x →
      ¬ (inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x) := fun x hx h => by
    rcases h with hD | hMk
    · have := hL.dp; unfold UserSecurity.spansDisjoint at this; unfold inSpanNat at hx hD; rcases this with d | d <;> omega
    · have := hL.mp; unfold UserSecurity.spansDisjoint at this; unfold inSpanNat at hx hMk; rcases this with d | d <;> omega
  have hFinish : ∀ (stPreTail : SvmState),
      100 ≤ stPreTail.stackSp.toNat → stPreTail.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → stPreTail.mem x = stPost.mem x) →
      (do
        storeU64 lp LegOff.rawBasis remRaw
        if remRaw == 0 then storeU8 lp LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData slotIdx curSlot
        Program.freeLegIfEmpty fData slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose lf shortfall) stPreTail = .ok () s' →
      ((s'.readU64 (lp + LegOff.lockedMm)).toNat + (stPost.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (stPost.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat) ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
        s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
          stPost.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) := fun stPreTail hLo hHi hPflSame hT => by
    have ⟨hBalT, hOthT⟩ := op12_victim_tail_lock_balance_and_otherLegs
      (by have := hL.mLo; omega) hL.mHi (by have := hL.pLo; omega) hL.pHi hL.mp hSlotLt (by omega) hHi hT
    have hTEq : stPreTail.readU64 (fData + PflOff.totalLockedMm) = stPost.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (by rw [h16]; have := hL.pHi; omega) fun x hx => hPflSame x (by unfold inSpan at hx; unfold inSpanNat; rw [h16] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hLEq : stPreTail.readU64 (lp + LegOff.lockedMm) = stPost.readU64 (lp + LegOff.lockedMm) :=
      readU64_eq_of_memEqRange (by rw [h96]; have := hL.pHi; omega) fun x hx => hPflSame x (by unfold inSpan at hx; unfold inSpanNat; rw [h96] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    rw [hTEq, hLEq] at hBalT
    exact ⟨hBalT, fun j hj hne off hoff => (hOthT j hj hne off hoff).trans (hPflSame _ (other_leg_not_in_hdr_or_leg hL.pHi hSlotLt hj hne hoff).2.2)⟩
  unfold op12PostFeeProg at hRun
  by_cases hm1 : (mode == 1) = true
  · replace hRun := ite_true_exec hm1 hRun
    obtain ⟨_, y1, hy1, hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.require_ok_elim hy1).2; subst y1
    obtain ⟨_, y2, hy2, hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.require_ok_elim hy2).2; subst y2
    obtain ⟨liqPfl, y3, hy3, hRun⟩ := bind_ok_elim hRun; have _ := UserSecurity.nextCursor_ok_pure hy3; subst y3
    have ⟨hLpHi, hPflDisjLp⟩ := hMode1Disj (beq_iff_eq.mp hm1) liqPfl hy3
    obtain ⟨liqOwner, y4, hy4, hRun⟩ := bind_ok_elim hRun; have _ := UserSecurity.nextCursor_ok_pure hy4; subst y4
    obtain ⟨_, y5, hy5, hRun⟩ := bind_ok_elim hRun; have _ := (ChainLift.perc_requireNonDup_ok hy5).2; subst y5
    obtain ⟨_, y6, hy6, hRun⟩ := bind_ok_elim hRun; have _ := (ChainLift.perc_requireNonDup_ok hy6).2; subst y6
    obtain ⟨_, y7, hy7, hRun⟩ := bind_ok_elim hRun; have ⟨_, hSigPost⟩ := UserSecurity.requireSigner_ok_pure hy7; subst y7
    obtain ⟨_, y8, hy8, hRun⟩ := bind_ok_elim hRun; have _ := UserSecurity.requireWritable_ok_pure hy8; subst y8
    obtain ⟨_, y9, hy9, hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.requireKeyNe_ok_pure hy9).1; subst y9
    obtain ⟨_, y10, hy10, hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.checkOwnedMagic_ok_pure hy10).1; subst y10
    obtain ⟨_, y11, hy11, hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.requireKeyEq_ok_pure hy11).1; subst y11
    obtain ⟨_, y12, hy12, hRun⟩ := bind_ok_elim hRun; have ⟨_, hOwnPost⟩ := requireKeyEq_ok hy12; subst y12
    obtain ⟨_, y13, hy13, hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.loadU64_ok_pure hy13).2; subst y13
    obtain ⟨_, y14, hy14, hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.require_ok_elim hy14).2; subst y14
    obtain ⟨liqSlot, y15, hy15, hRun⟩ := bind_ok_elim hRun
    have hLsLt : liqSlot.toNat < MAX_LEGS.toNat := by
      unfold Program.findOrAllocLegSlot at hy15
      obtain ⟨ex, z1, hz1, kz⟩ := bind_ok_elim hy15; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ hz1; subst z1
      by_cases hlt : ex < MAX_LEGS
      · replace kz := ite_true_exec hlt kz
        obtain ⟨_, z2, hz2, kz⟩ := bind_ok_elim kz; have _ := (UserSecurity.requireKeyEq_ok_pure hz2).1; subst z2
        cases kz; exact UInt64.lt_iff_toNat_lt.mp hlt
      · replace kz := ite_false_exec hlt kz
        obtain ⟨_, z2, hz2, kz⟩ := bind_ok_elim kz; have _ := (UserSecurity.loadU8_ok_pure hz2).2; subst z2
        obtain ⟨em, z3, hz3, kz⟩ := bind_ok_elim kz; have _ := UserSecurity.findEmptySlotLoop_ok_pure _ _ hz3; subst z3
        obtain ⟨_, z4, hz4, kz⟩ := bind_ok_elim kz; have ⟨hem, _⟩ := UserSecurity.require_ok_elim hz4; subst z4
        obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz; obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz
        obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz; obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz
        obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz; obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz
        obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz; obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz
        obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz; obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz
        obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz; obtain ⟨_, _, _, kz⟩ := bind_ok_elim kz
        cases kz; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hem)
    let R1 : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr liqPfl) PflOff.size.toNat x
    have ⟨_, _, hSp15Le, hSp15D, hM15⟩ := (cfs_findOrAllocLegSlot_in (R := R1) hLpHi (fun _ hx => Or.inr (Or.inr hx))).2 stPost liqSlot y15 (Nat.zero_le _) hSpHi hy15
    have hLbLp := legPtrAt_toNat hLpHi hLsLt
    have hLIn : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) PflOff.legStride.toNat x → inSpanNat (AccountView.dataPtr liqPfl) PflOff.size.toNat x := fun x hx => by
      unfold inSpanNat at hx ⊢; omega
    have hLR : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) PflOff.legStride.toNat x → R1 x := fun x hx => Or.inr (Or.inr (hLIn x hx))
    have hLNW : (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by omega
    obtain ⟨liqSide, y16, hy16, hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.loadU8_ok_pure hy16).2; subst y16
    obtain ⟨_, y17, hy17, hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.require_ok_elim hy17).2; subst y17
    obtain ⟨_, y18, hy18, hRun⟩ := bind_ok_elim hRun
    have ⟨_, _, hSp18Le, hSp18D, hM18⟩ := (cfs_settleAndRefreshLeg_in (R := R1) false false (Nat.le_of_lt hL.dHi)
      (by have := hL.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hLpHi hLsLt
      (fun _ hx => Or.inl hx) (fun _ hx => Or.inr (Or.inl (by unfold inSpanNat at hx ⊢; have : MktOff.size.toNat = 416 := rfl; omega)))
      (fun _ hx => Or.inr (Or.inr hx))).2 y15 _ y18 (by omega) (Nat.le_trans hSp15Le hSpHi) hy18
    let PostRes : Prop :=
      (s'.readU64 (lp + LegOff.lockedMm)).toNat + (stPost.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (stPost.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
        s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
          stPost.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off))
    have hRestM1 : ∀ (y19 : SvmState), y19.stackSp.toNat ≤ STACK_MEM_HI.toNat → 800 ≤ y19.stackSp.toNat →
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R1 x → y19.mem x = stPost.mem x) →
        (do Program.addU64At (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) LegOff.rawBasis rawClose
            Program.syncLegMargins mData (AccountView.dataPtr liqPfl) liqSlot curSlot
            Program.requirePortfolioIm (AccountView.dataPtr liqPfl) freshCtx curSlot
            storeU64 lp LegOff.rawBasis remRaw
            if remRaw == 0 then storeU8 lp LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
            Program.syncLegMargins mData fData slotIdx curSlot
            Program.freeLegIfEmpty fData slotIdx
            log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose lf shortfall) y19 = .ok () s' →
        PostRes := fun y19 h19Hi h19Lo h19M k19 => by
      obtain ⟨_, y20, hy20, k19⟩ := bind_ok_elim k19; have ⟨_, _, hS20, hD20, hM20⟩ := (cfs_addU64At_in (R := R1) (sz := PflOff.legStride.toNat) hLNW (by decide) hLR).2 y19 () y20 (Nat.zero_le _) h19Hi hy20
      obtain ⟨_, y21, hy21, k19⟩ := bind_ok_elim k19; have ⟨_, _, hS21, hD21, hM21⟩ := (cfs_syncLegMargins_in (R := R1) hLpHi hLsLt (fun _ hx => Or.inr (Or.inr hx))).2 y20 () y21 (by omega) (Nat.le_trans hS20 h19Hi) hy21
      obtain ⟨_, y22, hy22, k19⟩ := bind_ok_elim k19; have ⟨_, _, hS22, hD22, hM22⟩ := (cfs_requirePortfolioIm (R := R1) _ _ _).2 y21 () y22 (by omega) (Nat.le_trans hS21 (Nat.le_trans hS20 h19Hi)) hy22
      exact hFinish y22 (by omega) (Nat.le_trans hS22 (Nat.le_trans hS21 (Nat.le_trans hS20 h19Hi)))
        (fun x hx => by
          have hNR : ¬ R1 x := fun h => h.elim (fun hD => hPflNotDM x hx (Or.inl hD)) (fun h2 => h2.elim (fun hMk => hPflNotDM x hx (Or.inr hMk))
            (fun hLp => by unfold UserSecurity.spansDisjoint at hPflDisjLp; unfold inSpanNat at hx hLp; rcases hPflDisjLp with d | d <;> omega))
          have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; have := hL.pLo; omega
          exact (hM22 x hLo hNR).trans ((hM21 x hLo hNR).trans ((hM20 x hLo hNR).trans (h19M x hLo hNR)))) k19
    have ⟨hBal, hOth⟩ : PostRes := by
      by_cases hFl : (liqSide == SIDE_FLAT) = true
      · replace hRun := ite_true_exec hFl hRun
        obtain ⟨_, z1, hz1, hRun⟩ := bind_ok_elim hRun; have ⟨_, _, hSz1, hDz1, hMz1⟩ := (cfs_storeU8_in (R := R1) (sz := PflOff.legStride.toNat) hLNW (by decide) hLR).2 y18 () z1 (Nat.zero_le _) (Nat.le_trans hSp18Le (Nat.le_trans hSp15Le hSpHi)) hz1
        obtain ⟨_, z2, hz2, hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.loadU64_ok_pure hz2).2; subst z2
        obtain ⟨_, z3, hz3, hRun⟩ := bind_ok_elim hRun; have ⟨_, _, hSz3, hDz3, hMz3⟩ := (cfs_storeU64_in (R := R1) (sz := PflOff.legStride.toNat) hLNW (by decide) hLR).2 z1 () z3 (Nat.zero_le _) (Nat.le_trans hSz1 (Nat.le_trans hSp18Le (Nat.le_trans hSp15Le hSpHi))) hz3
        obtain ⟨_, z4, hz4, hRun⟩ := bind_ok_elim hRun; have ⟨_, _, hSz4, hDz4, hMz4⟩ := (cfs_addU64At_in (R := R1) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => Or.inr (Or.inl hx))).2 z3 () z4 (Nat.zero_le _) (Nat.le_trans hSz3 (Nat.le_trans hSz1 (Nat.le_trans hSp18Le (Nat.le_trans hSp15Le hSpHi)))) hz4
        exact hRestM1 z4 (Nat.le_trans hSz4 (Nat.le_trans hSz3 (Nat.le_trans hSz1 (Nat.le_trans hSp18Le (Nat.le_trans hSp15Le hSpHi))))) (by omega)
          (fun x hLo hNR => (hMz4 x hLo hNR).trans ((hMz3 x hLo hNR).trans ((hMz1 x hLo hNR).trans ((hM18 x hLo hNR).trans (hM15 x hLo hNR))))) hRun
      · replace hRun := ite_false_exec hFl hRun
        exact hRestM1 y18 (Nat.le_trans hSp18Le (Nat.le_trans hSp15Le hSpHi)) (by omega)
          (fun x hLo hNR => (hM18 x hLo hNR).trans (hM15 x hLo hNR)) hRun
    exact ⟨hBal, hOth, fun _ => ⟨liqPfl, liqOwner, hy3, hy4, hSigPost, hOwnPost⟩⟩
  · replace hRun := ite_false_exec hm1 hRun
    let R0 : UInt64 → Prop := fun x => inSpanNat mData MktOff.size.toNat x
    obtain ⟨_, m1, hm1', hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.loadU64_ok_pure hm1').2; subst m1
    obtain ⟨_, m2, hm2', hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.loadU64_ok_pure hm2').2; subst m2
    obtain ⟨_, m3, hm3', hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.loadU64_ok_pure hm3').2; subst m3
    obtain ⟨_, m4, hm4', hRun⟩ := bind_ok_elim hRun; have _ := (UserSecurity.loadU64_ok_pure hm4').2; subst m4
    obtain ⟨effProp, m5, hm5', hRun⟩ := bind_ok_elim hRun; have ⟨_, _, hSm5, hDm5, hMm5⟩ := (cfs_proportionalOiForRawU64 (R := R0) _ _ _).2 stPost effProp m5 (by omega) hSpHi hm5'
    obtain ⟨rL', m6, hm6', hRun⟩ := bind_ok_elim hRun; have ⟨_, _, _, _⟩ := UserSecurity.checkedSub64_ok_pure hm6'; subst m6
    obtain ⟨rS', m7, hm7', hRun⟩ := bind_ok_elim hRun; have ⟨_, _, _, _⟩ := UserSecurity.checkedSub64_ok_pure hm7'; subst m7
    let PostRes0 : Prop :=
      (s'.readU64 (lp + LegOff.lockedMm)).toNat + (stPost.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (stPost.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
        s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
          stPost.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off))
    have hM0Stores : ∀ (stM : SvmState) (effV : UInt64), 1000 ≤ stM.stackSp.toNat → stM.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R0 x → stM.mem x = stPost.mem x) →
        (do let oiL' := stPost.readU64 (mData + MktOff.oiLong) - effV
            let oiS' := stPost.readU64 (mData + MktOff.oiShort) - effV
            SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
            storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
            storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
            storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
            storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
            if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
            storeU64 lp LegOff.rawBasis remRaw
            if remRaw == 0 then storeU8 lp LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
            Program.syncLegMargins mData fData slotIdx curSlot
            Program.freeLegIfEmpty fData slotIdx
            log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose lf shortfall) stM = .ok () s' → PostRes0 := fun stM effV hMLoM hMHiM hMM kM => by
      obtain ⟨_, a0, ha0, kM⟩ := bind_ok_elim kM; have _ := (UserSecurity.require_ok_elim ha0).2; subst a0
      obtain ⟨_, a1, ha1, kM⟩ := bind_ok_elim kM; have ⟨_, _, hSa1, hDa1, hMa1⟩ := (cfs_storeU64_in (R := R0) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => hx)).2 stM () a1 (Nat.zero_le _) hMHiM ha1
      obtain ⟨_, a2, ha2, kM⟩ := bind_ok_elim kM; have ⟨_, _, hSa2, hDa2, hMa2⟩ := (cfs_storeU64_in (R := R0) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => hx)).2 a1 () a2 (Nat.zero_le _) (Nat.le_trans hSa1 hMHiM) ha2
      obtain ⟨_, a3, ha3, kM⟩ := bind_ok_elim kM; have ⟨_, _, hSa3, hDa3, hMa3⟩ := (cfs_storeU64_in (R := R0) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => hx)).2 a2 () a3 (Nat.zero_le _) (Nat.le_trans hSa2 (Nat.le_trans hSa1 hMHiM)) ha3
      obtain ⟨_, a4, ha4, kM⟩ := bind_ok_elim kM; have ⟨_, _, hSa4, hDa4, hMa4⟩ := (cfs_storeU64_in (R := R0) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => hx)).2 a3 () a4 (Nat.zero_le _) (Nat.le_trans hSa3 (Nat.le_trans hSa2 (Nat.le_trans hSa1 hMHiM))) ha4
      obtain ⟨_, a5, ha5, kM⟩ := bind_ok_elim kM; have ⟨_, _, hSa5, hDa5, hMa5⟩ := (cfs_deriveAdlU64 (R := R0) _ _).2 a4 _ a5 (by omega) (Nat.le_trans hSa4 (Nat.le_trans hSa3 (Nat.le_trans hSa2 (Nat.le_trans hSa1 hMHiM)))) ha5
      obtain ⟨_, a6, ha6, kM⟩ := bind_ok_elim kM; have ⟨_, _, hSa6, hDa6, hMa6⟩ := (cfs_storeU64_in (R := R0) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => hx)).2 a5 () a6 (Nat.zero_le _) (Nat.le_trans hSa5 (Nat.le_trans hSa4 (Nat.le_trans hSa3 (Nat.le_trans hSa2 (Nat.le_trans hSa1 hMHiM))))) ha6
      obtain ⟨_, a7, ha7, kM⟩ := bind_ok_elim kM; have ⟨_, _, hSa7, hDa7, hMa7⟩ := (cfs_deriveAdlU64 (R := R0) _ _).2 a6 _ a7 (by omega) (Nat.le_trans hSa6 (Nat.le_trans hSa5 (Nat.le_trans hSa4 (Nat.le_trans hSa3 (Nat.le_trans hSa2 (Nat.le_trans hSa1 hMHiM)))))) ha7
      obtain ⟨_, a8, ha8, kM⟩ := bind_ok_elim kM; have ⟨_, _, hSa8, hDa8, hMa8⟩ := (cfs_storeU64_in (R := R0) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => hx)).2 a7 () a8 (Nat.zero_le _) (Nat.le_trans hSa7 (Nat.le_trans hSa6 (Nat.le_trans hSa5 (Nat.le_trans hSa4 (Nat.le_trans hSa3 (Nat.le_trans hSa2 (Nat.le_trans hSa1 hMHiM))))))) ha8
      have hA8Hi : a8.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSa8 (Nat.le_trans hSa7 (Nat.le_trans hSa6 (Nat.le_trans hSa5 (Nat.le_trans hSa4 (Nat.le_trans hSa3 (Nat.le_trans hSa2 (Nat.le_trans hSa1 hMHiM)))))))
      have hA8M : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R0 x → a8.mem x = stPost.mem x := fun x hLo hNR =>
        (hMa8 x hLo hNR).trans ((hMa7 x hLo hNR).trans ((hMa6 x hLo hNR).trans ((hMa5 x hLo hNR).trans
          ((hMa4 x hLo hNR).trans ((hMa3 x hLo hNR).trans ((hMa2 x hLo hNR).trans ((hMa1 x hLo hNR).trans (hMM x hLo hNR))))))))
      have hEnd : ∀ (a9 : SvmState), 100 ≤ a9.stackSp.toNat → a9.stackSp.toNat ≤ STACK_MEM_HI.toNat →
          (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R0 x → a9.mem x = stPost.mem x) → _ → _ := fun a9 h9Lo h9Hi h9M k9 =>
        hFinish a9 h9Lo h9Hi (fun x hx => h9M x (by unfold inSpanNat at hx; have := hL.pLo; omega) (fun hMk => hPflNotDM x hx (Or.inr hMk))) k9
      by_cases hZ : (rL' == 0 && rS' == 0) = true
      · simp only [hZ, Bool.true_and] at kM
        obtain ⟨tp, a9, ha9, kM⟩ := bind_ok_elim kM; have _ := (UserSecurity.loadU64_ok_pure ha9).2; subst a9
        by_cases htp : (tp == 0) = true
        · replace kM := ite_true_exec htp kM
          obtain ⟨_, a10, ha10, kM⟩ := bind_ok_elim kM; have ⟨_, _, hSa10, hDa10, hMa10⟩ := (cfs_storeU8_in (R := R0) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => hx)).2 a8 () a10 (Nat.zero_le _) hA8Hi ha10
          exact hEnd a10 (by omega) (Nat.le_trans hSa10 hA8Hi) (fun x hLo hNR => (hMa10 x hLo hNR).trans (hA8M x hLo hNR)) kM
        · replace kM := ite_false_exec htp kM; exact hEnd a8 (by omega) hA8Hi hA8M kM
      · simp only [hZ, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at kM; exact hEnd a8 (by omega) hA8Hi hA8M kM
    have hOiL := (UserSecurity.loadU64_ok_pure hm1').1; have hOiS := (UserSecurity.loadU64_ok_pure hm2').1
    rw [hOiL, hOiS] at hRun
    let minOi0 := if stPost.readU64 (mData + MktOff.oiLong) < stPost.readU64 (mData + MktOff.oiShort) then stPost.readU64 (mData + MktOff.oiLong) else stPost.readU64 (mData + MktOff.oiShort)
    let eff0 := if effProp < minOi0 then effProp else minOi0
    have ⟨hBal, hOth⟩ : PostRes0 := by
      by_cases hDust : eff0 < minOi0
      · replace hRun := ite_true_exec hDust hRun
        obtain ⟨d1, m8, hm8, hRun⟩ := bind_ok_elim hRun
        have ⟨_, _, hSm8, hDm8, hMm8⟩ := (cfs_deriveAdlU64 (R := R0) _ _).2 m5 d1 m8 (by omega) (Nat.le_trans hSm5 hSpHi) hm8
        obtain ⟨d2, m9, hm9, hRun⟩ := bind_ok_elim hRun
        have ⟨_, _, hSm9, hDm9, hMm9⟩ := (cfs_deriveAdlU64 (R := R0) _ _).2 m8 d2 m9 (by omega) (Nat.le_trans hSm8 (Nat.le_trans hSm5 hSpHi)) hm9
        by_cases hSnap : ((decide (rL' > 0) && (d1 == 0)) || (decide (rS' > 0) && (d2 == 0))) = true
        · simp only [hSnap, ↓reduceIte] at hRun
          exact hM0Stores m9 minOi0 (by omega) (Nat.le_trans hSm9 (Nat.le_trans hSm8 (Nat.le_trans hSm5 hSpHi)))
            (fun x hLo hNR => (hMm9 x hLo hNR).trans ((hMm8 x hLo hNR).trans (hMm5 x hLo hNR))) hRun
        · simp only [hSnap, Bool.false_eq_true, ↓reduceIte] at hRun
          exact hM0Stores m9 eff0 (by omega) (Nat.le_trans hSm9 (Nat.le_trans hSm8 (Nat.le_trans hSm5 hSpHi)))
            (fun x hLo hNR => (hMm9 x hLo hNR).trans ((hMm8 x hLo hNR).trans (hMm5 x hLo hNR))) hRun
      · replace hRun := ite_false_exec hDust hRun
        exact hM0Stores m5 eff0 (by omega) (Nat.le_trans hSm5 hSpHi) hMm5 hRun
    exact ⟨hBal, hOth, fun hm => absurd (beq_iff_eq.mpr hm) hm1⟩

/-- **Compiled Op 12 (`handleLiquidate`) Victim & Takeover Bounded Event**:
    Single unified peel combining `U4U6Compiled.compiled_handleLiquidate_liqFee_exact_and_bounded`,
    exact unhealthy trigger (`0 < shortfall ∨ eq < legMm`), victim locked-MM conservation
    `L' + T = L + T'` (P1 firewall), other 7 legs bit-identical, AND mode-1 takeover signer! -/
theorem compiled_op12_victim_and_takeover_bounded {input : Ptr} {s s' : SvmState}
    (hSpLo : 4096 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx liqFee : UInt64)
      (sClk sRef : SvmState)
      (shortfall rawClose freeCap legLock legMm posPnl availCap eq markP adlSide closeEff notional maxFee : UInt64),
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
      let fData := AccountView.dataPtr pfl; let lp := Program.legPtrAt fData slotIdx
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok liqTok s ∧ AccountView.nextCursor liqTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      s.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      Program.getClockSlot s = .ok s.slot sClk ∧
      Program.settleAndRefreshLeg dData mData fData slotIdx s.slot false true sClk = .ok shortfall sRef ∧
      freeCap = sRef.readU64 (fData + PflOff.capital) ∧
      legLock = sRef.readU64 (lp + LegOff.lockedMm) ∧
      legMm   = sRef.readU64 (lp + LegOff.cachedMm) ∧
      posPnl  = sRef.readU64 (lp + LegOff.posPnl) ∧
      availCap.toNat = freeCap.toNat + legLock.toNat ∧
      eq.toNat = availCap.toNat + posPnl.toNat ∧
      (0 < shortfall.toNat ∨ eq.toNat < legMm.toNat) ∧
      rawClose.toNat ≤ (sClk.readU64 (lp + LegOff.rawBasis)).toNat ∧
      liqFee.toNat = UserLpInvariants.liqFeeFormula maxFee.toNat legMm.toNat eq.toNat availCap.toNat shortfall.toNat ∧
      liqFee.toNat ≤ maxFee.toNat ∧ liqFee.toNat ≤ availCap.toNat ∧
      (UserSecurity.ValidLayout1 dData mData fData →
       ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat → (AccountView.keyPtr mkt).toNat + 32 < 2 ^ 64 →
       s.readU8 (lp + LegOff.active) ≠ 0 ∧
       LeanSVM.Verify.readPubkey s (lp + LegOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
       markP = sRef.readU64 (mData + MktOff.markPrice) ∧
       adlSide = sRef.readU64 (mData + (if sClk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)) ∧
       closeEff.toNat = (rawClose.toNat * adlSide.toNat) / ADL_ONE.toNat ∧
       notional.toNat = (closeEff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ∧
       maxFee.toNat = (notional.toNat * (sRef.readU64 (mData + MktOff.liqFeeBps)).toNat) / BPS_DEN.toNat ∧
       (UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler →
        UserSecurity.ValidAccBuf tokProg 0 →
        UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 dData DexOff.size →
        UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 mData MktOff.size →
        UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 fData PflOff.size →
        UserSecurity.Op12TokDisj dex mkt pfl vaultPda liqTok →
        ((if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) = 1 →
          ∀ (st : SvmState) (liqPfl : AccountView),
            (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
              ¬ UserSecurity.inSpan dData DexOff.size a → ¬ UserSecurity.inSpan mData MktOff.size a →
              ¬ UserSecurity.inSpan fData PflOff.size a →
              ¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE a →
              ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok) UserSecurity.SPL_TOKEN_SIZE a →
              st.mem a = s.mem a) →
            AccountView.nextCursor tokProg st = .ok liqPfl st →
            (AccountView.dataPtr liqPfl).toNat + PflOff.size.toNat < 2 ^ 64 ∧
            UserSecurity.spansDisjoint fData PflOff.size (AccountView.dataPtr liqPfl) PflOff.size) →
        (s'.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
          (s.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
        (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
          s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
            s.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) ∧
        ((if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) = 1 →
         ∃ (stPost : SvmState) (liqPfl liqOwner : AccountView),
           (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
             ¬ UserSecurity.inSpan dData DexOff.size a → ¬ UserSecurity.inSpan mData MktOff.size a →
             ¬ UserSecurity.inSpan fData PflOff.size a →
             ¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE a →
             ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok) UserSecurity.SPL_TOKEN_SIZE a →
             stPost.mem a = s.mem a) ∧
           AccountView.nextCursor tokProg stPost = .ok liqPfl stPost ∧
           AccountView.nextCursor liqPfl stPost = .ok liqOwner stPost ∧
           stPost.mem (liqOwner + ABI.accIsSignerOffset) ≠ 0 ∧
           LeanSVM.Verify.readPubkey stPost (AccountView.keyPtr liqOwner) =
             LeanSVM.Verify.readPubkey stPost (AccountView.dataPtr liqPfl + PflOff.owner)))) := by
  have hAccEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  have hSMHiEq : UserSecurity.STACK_MEM_HI.toNat = STACK_MEM_HI.toNat := rfl
  have hU4 := U4U6Compiled.compiled_handleLiquidate_liqFee_exact_and_bounded (by omega) (by rw [hSMHiEq]; exact hSpHi) hCall
  obtain ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, side,
    mid, slotIdx, rawClose, shortfall, freeCap, legLock, legMm, posPnl, availCap, eq, markP, adlSide,
    closeEff, notional, maxFee, liqFee, sClk, sRef, _, _,
    hP0, hN1, hN2, hN3, hN4, hN5, hN6, hClk, hMidEq, hFind, hSlotLt, hSideEq,
    hSettle, hFC, hLL, hLM, hPP, hRawCloseEq, _, hAvN, _, hEqN,
    _, hForm, hLeMax, hLeAv, _, _, _, _, hOfL⟩ := hU4
  have hRawCloseLe : rawClose.toNat ≤ (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat := by
    rw [hRawCloseEq]; dsimp only
    by_cases hc : (shortfall > 0 || (freeCap == 0 && legLock == 0) ||
        (if ix.len ≥ 10 then s.readU64 (ix.ptr + 2) else 0) == 0 ||
        (if ix.len ≥ 10 then s.readU64 (ix.ptr + 2) else 0) >= sClk.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)) = true
    · simp only [hc, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hNotGe : ¬ ((if ix.len ≥ 10 then s.readU64 (ix.ptr + 2) else 0) >= sClk.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)) :=
        fun hge => hc (by simp [hge])
      exact Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hNotGe (UInt64.le_iff_toNat_le.mpr h)))
  unfold Program.handleLiquidate at hCall
  obtain ⟨⟨n0, dex0, ix0, pid0⟩, x0, hx0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure hx0; subst x0; rw [hP0] at hx0; cases hx0
  obtain ⟨_, x1, hx1, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hx1).2; subst x1
  obtain ⟨mkt0, x2, hx2, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure hx2; subst x2; rw [hN1] at hx2; cases hx2
  obtain ⟨pfl0, x3, hx3, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure hx3; subst x3; rw [hN2] at hx3; cases hx3
  obtain ⟨lt0, x4, hx4, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure hx4; subst x4; rw [hN3] at hx4; cases hx4
  obtain ⟨mi0, x5, hx5, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure hx5; subst x5; rw [hN4] at hx5; cases hx5
  obtain ⟨vp0, x6, hx6, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure hx6; subst x6; rw [hN5] at hx6; cases hx6
  obtain ⟨tp0, x7, hx7, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure hx7; subst x7; rw [hN6] at hx7; cases hx7
  obtain ⟨_, x8, hx8, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok hx8).2; subst x8
  obtain ⟨_, x9, hx9, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok hx9).2; subst x9
  obtain ⟨_, x10, hx10, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok hx10).2; subst x10
  obtain ⟨_, x11, hx11, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok hx11).2; subst x11
  obtain ⟨_, x12, hx12, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok hx12).2; subst x12
  obtain ⟨_, x13, hx13, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok hx13).2; subst x13
  obtain ⟨_, x14, hx14, k⟩ := bind_ok_elim k; have _ := (ChainLift.perc_requireNonDup_ok hx14).2; subst x14
  obtain ⟨mode, x15, hx15, k⟩ := bind_ok_elim k; have _ := UserSecurity.loadOptU8_ok_pure hx15; subst x15
  have hModeEq : mode = if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0 := by
    unfold Program.loadOptU8 at hx15; by_cases hc : ix.len > 1 <;> simp only [hc, ↓reduceIte, Pure.pure, SolanaM.pure] at hx15 ⊢
    · exact (UserSecurity.loadU8_ok_pure hx15).1
    · cases hx15; rfl
  obtain ⟨_, x16, hx16, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hx16).2; subst x16
  obtain ⟨reqClose, x17, hx17, k⟩ := bind_ok_elim k; have _ := UserSecurity.loadOptU64_ok_pure hx17; subst x17
  obtain ⟨_, x18, hx18, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure hx18; subst x18
  obtain ⟨_, x19, hx19, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure hx19; subst x19
  obtain ⟨_, x20, hx20, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure hx20; subst x20
  obtain ⟨_, x21, hx21, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure hx21).1; subst x21
  obtain ⟨_, x22, hx22, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure hx22).1; subst x22
  obtain ⟨_, x23, hx23, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure hx23).1; subst x23
  obtain ⟨_, x24, hx24, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure hx24).1; subst x24
  obtain ⟨_, x25, hx25, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure hx25).1; subst x25
  obtain ⟨_, x26, hx26, k⟩ := bind_ok_elim k; have ⟨_, hTokId, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure hx26; subst x26
  obtain ⟨_, x27, hx27, k⟩ := bind_ok_elim k; have ⟨_, hLtNeVp⟩ := UserSecurity.requireKeyNe_ok_pure hx27; subst x27
  obtain ⟨st, x28, hx28, k⟩ := bind_ok_elim k; have ⟨hst, _⟩ := UserSecurity.loadU8_ok_pure hx28; subst x28
  obtain ⟨_, x29, hx29, k⟩ := bind_ok_elim k; have ⟨hStOk, _⟩ := UserSecurity.require_ok_elim hx29; subst x29
  have hStAct : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE := by rw [← hst]; exact beq_iff_eq.mp hStOk
  obtain ⟨curSlot, c1, hc1, k⟩ := bind_ok_elim k; rw [hClk] at hc1; cases hc1
  obtain ⟨_, c2, hc2, k⟩ := bind_ok_elim k
  have hc2Eq : c2 = sClk := by
    unfold Program.checkOracleFresh at hc2
    obtain ⟨_, b1, hb1, hc2⟩ := bind_ok_elim hc2; have _ := (UserSecurity.loadU64_ok_pure hb1).2; subst b1
    obtain ⟨_, b2, hb2, hc2⟩ := bind_ok_elim hc2; have _ := (UserSecurity.loadU64_ok_pure hb2).2; subst b2
    exact (UserSecurity.require_ok_elim hc2).2
  subst c2
  obtain ⟨mid0, c3, hc3, k⟩ := bind_ok_elim k; have ⟨hMid0, _⟩ := UserSecurity.loadU64_ok_pure hc3; subst c3
  have hMidSame : mid0 = mid := hMid0.trans hMidEq.symm; rw [hMidSame] at k
  obtain ⟨sl0, c4, hc4, k⟩ := bind_ok_elim k; rw [hFind] at hc4; cases hc4
  obtain ⟨_, c5, hc5, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hc5).2; subst c5
  obtain ⟨_, c6, hc6, k⟩ := bind_ok_elim k; have ⟨_, hMkClk⟩ := requireKeyEq_ok hc6; subst c6
  obtain ⟨side0, c7, hc7, k⟩ := bind_ok_elim k; have ⟨hSide0, _⟩ := UserSecurity.loadU8_ok_pure hc7; subst c7
  have hSideSame : side0 = side := hSide0.trans hSideEq.symm; rw [hSideSame] at k
  obtain ⟨rawB0, c8, hc8, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hc8).2; subst c8
  obtain ⟨_, c9, hc9, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hc9).2; subst c9
  obtain ⟨sf0, sRef0, hRef0, k⟩ := bind_ok_elim k; rw [hSettle] at hRef0; cases hRef0
  obtain ⟨fc0, r1, hr1, k⟩ := bind_ok_elim k; have ⟨hfc0, _⟩ := UserSecurity.loadU64_ok_pure hr1; subst r1
  obtain ⟨ll0, r2, hr2, k⟩ := bind_ok_elim k; have ⟨hll0, _⟩ := UserSecurity.loadU64_ok_pure hr2; subst r2
  obtain ⟨lm0, r3, hr3, k⟩ := bind_ok_elim k; have ⟨hlm0, _⟩ := UserSecurity.loadU64_ok_pure hr3; subst r3
  obtain ⟨pp0, r4, hr4, k⟩ := bind_ok_elim k; have ⟨hpp0, _⟩ := UserSecurity.loadU64_ok_pure hr4; subst r4
  have hfcEq : fc0 = freeCap := hfc0.trans hFC.symm; rw [hfcEq] at k
  have hllEq : ll0 = legLock := hll0.trans hLL.symm; rw [hllEq] at k
  have hlmEq : lm0 = legMm := hlm0.trans hLM.symm; rw [hlmEq] at k
  have hppEq : pp0 = posPnl := hpp0.trans hPP.symm; rw [hppEq] at k
  obtain ⟨mktArr, r5, hr5, k⟩ := bind_ok_elim k
  obtain ⟨_, r6, hr6, k⟩ := bind_ok_elim k; have hsr6 := UserSecurity.storeU64_ok_pure hr6
  let rcExpr : UInt64 := if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqClose == 0 || reqClose >= rawB0 then rawB0 else reqClose
  have hTrail : ∃ (trailStart trailCnt : UInt64),
      (do
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 trailStart
        storeU64 freshCtx 32 trailCnt
        Program.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx s.slot 0 false
        let availCap ← checkedAdd64 freeCap legLock
        let eq ← checkedAdd64 availCap posPnl
        SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
        let markP ← loadU64 (AccountView.dataPtr mkt) MktOff.markPrice
        let adlSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
        let closeEff ← LeanSVM.Math.mulDiv64 rcExpr adlSide ADL_ONE
        let notional ← LeanSVM.Math.mulDiv64Ceil closeEff markP POS_SCALE
        let maxFee ← LeanSVM.Math.mulDiv64 notional (← loadU64 (AccountView.dataPtr mkt) MktOff.liqFeeBps) BPS_DEN
        let deficit := if legMm > eq then legMm - eq else 0
        let feeFloor := maxFee >>> 2
        let targetFee := if shortfall > 0 then maxFee else let g := if deficit > feeFloor then deficit else feeFloor; if g < maxFee then g else maxFee
        let liqFee := if targetFee < availCap then targetFee else availCap
        if rawB0 - rcExpr > 0 then
          let minMm ← loadU64 (AccountView.dataPtr mkt) MktOff.minMm
          let mmBps ← loadU64 (AccountView.dataPtr mkt) MktOff.mmBps
          let remEff ← LeanSVM.Math.mulDiv64 (rawB0 - rcExpr) adlSide ADL_ONE
          let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
          let postAvail := availCap - liqFee
          let postEq ← checkedAdd64 postAvail posPnl
          SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
        if liqFee > 0 then
          let feeFree := if liqFee < freeCap then liqFee else freeCap
          let feeLock := liqFee - feeFree
          if feeFree > 0 then storeU64 (AccountView.dataPtr pfl) PflOff.capital (freeCap - feeFree)
          if feeLock > 0 then
            storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
            Program.subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
          Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
          Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
          let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          LeanSVM.CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
        op12PostFeeProg n dex mkt pfl tokProg progId mode side mid slotIdx
          rcExpr (rawB0 - rcExpr) liqFee shortfall s.slot freshCtx) r6 = .ok () s' := by
    by_cases hm1 : (mode == 1) = true
    · replace k := ite_true_exec hm1 k
      obtain ⟨_, a, ha, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim ha).2; subst a
      obtain ⟨_, a, ha, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure ha; subst a
      obtain ⟨_, a, ha, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure ha; subst a
      obtain ⟨ts, a, ha, k⟩ := ite_jp_bind_elim k
      have haEq : a = r6 := by
        by_cases hc : (if n > 9 then n - 9 else 0) > 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)] at ha; exact UserSecurity.nextCursor_ok_pure ha
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at ha; cases ha; rfl
      subst a
      obtain ⟨⟨_, _⟩, b, hb, k⟩ := bind_ok_elim k; cases hb
      exact ⟨ts, _, k⟩
    · replace k := ite_false_exec hm1 k
      obtain ⟨ts, a, ha, k⟩ := ite_jp_bind_elim k
      have haEq : a = r6 := by
        by_cases hc : (if n > 7 then n - 7 else 0) > 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)] at ha; exact UserSecurity.nextCursor_ok_pure ha
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at ha; cases ha; rfl
      subst a
      obtain ⟨⟨_, _⟩, b, hb, k⟩ := bind_ok_elim k; cases hb
      exact ⟨ts, _, k⟩
  obtain ⟨trailStart, trailCnt, k⟩ := hTrail
  obtain ⟨freshCtx, r8, hr8, k⟩ := bind_ok_elim k
  obtain ⟨_, r9, hr9, k⟩ := bind_ok_elim k; have hsr9 := UserSecurity.storeU64_ok_pure hr9
  obtain ⟨_, r10, hr10, k⟩ := bind_ok_elim k; have hsr10 := UserSecurity.storeU64_ok_pure hr10
  obtain ⟨_, r11, hr11, k⟩ := bind_ok_elim k; have hsr11 := UserSecurity.storeU64_ok_pure hr11
  obtain ⟨_, r12, hr12, k⟩ := bind_ok_elim k; have hsr12 := UserSecurity.storeU64_ok_pure hr12
  obtain ⟨_, r13, hr13, k⟩ := bind_ok_elim k; have hsr13 := UserSecurity.storeU64_ok_pure hr13
  obtain ⟨_, r14, hr14, k⟩ := bind_ok_elim k
  obtain ⟨av0, r15, hr15, k⟩ := bind_ok_elim k; have ⟨_, hav0N, _, _⟩ := UserSecurity.checkedAdd64_ok_pure hr15; subst r15
  obtain ⟨eq0, r16, hr16, k⟩ := bind_ok_elim k; have ⟨_, heq0N, _, _⟩ := UserSecurity.checkedAdd64_ok_pure hr16; subst r16
  obtain ⟨_, r17, hr17, k⟩ := bind_ok_elim k; have ⟨hUnhB, _⟩ := UserSecurity.require_ok_elim hr17; subst r17
  have hUnh : 0 < shortfall.toNat ∨ eq.toNat < legMm.toNat := by
    have hEqSame : eq0.toNat = eq.toNat := by omega
    rcases Bool.or_eq_true _ _ |>.mp hUnhB with hSf | hLt
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSf))
    · exact Or.inr (by rw [← hEqSame]; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLt))
  refine ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, slotIdx, liqFee, sClk, sRef,
    shortfall, rawClose, freeCap, legLock, legMm, posPnl, availCap, eq, markP, adlSide, closeEff, notional, maxFee,
    hP0, hN1, hN2, hN3, hN4, hN5, hN6, hStAct, hSlotLt, hClk, hSettle, hFC, hLL, hLM, hPP, hAvN, hEqN, hUnh,
    hRawCloseLe, hForm, hLeMax, hLeAv, fun hL hMkLo hMkHi => ?_⟩
  have ⟨_, hMP, hAdl, hCl, hNt, hMF, _⟩ := hOfL hL
  have ⟨_, _, hSpClkLe, hSpClkDrop, hMClk⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s s.slot sClk (by omega) hSpHi hClk
  have hLb := legPtrAt_toNat hL.pHi hSlotLt
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hActDirect : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0 := by
    have hActClk := findLegLoop_active_ne_zero' (AccountView.dataPtr pfl) mid slotIdx sClk hFind hSlotLt
    change s.mem _ ≠ 0; rwa [← hMClk _ (by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; have := hL.pLo; omega) id]
  have hMkDirect : LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := by
    have hOff := u64_add_toNat_noWrap (a := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) (b := LegOff.market) (by have := hL.pHi; have : LegOff.market.toNat = 16 := rfl; omega)
    have h1 := ChainLift.readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := s) (by rw [hOff]; have := hL.pLo; omega) (by rw [hOff]; have := hL.pHi; have : LegOff.market.toNat = 16 := rfl; omega) (fun x hx _ => hMClk x hx id)
    exact h1.symm.trans (hMkClk.symm.trans (ChainLift.readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := s) hMkLo hMkHi (fun x hx _ => hMClk x hx id)))
  refine ⟨hActDirect, hMkDirect, hMP, by rw [← hSideEq]; exact hAdl, hCl, hNt, hMF,
    fun hSplLaw hTpBuf hTpD hTpM hTpP hTokDisj hMode1Disj => ?_⟩
  have hClkHi : sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSpClkLe hSpHi
  have ⟨hBalRef, hOthRef⟩ := settleAndRefreshLeg_lock_balance_and_otherLegs hL hSlotLt (by omega) hClkHi hSettle
  let RRef : UInt64 → Prop := fun a =>
    UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a ∨
    UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a ∨
    UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a
  have hSRefSp := (cfs_settleAndRefreshLeg_hl (R := RRef) false true (Nat.le_of_lt hL.dHi)
    (by have := hL.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hL.pHi hSlotLt
    (fun _ hx => Or.inl hx)
    (fun _ hx => Or.inr (Or.inl ⟨hx.1, by unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; omega⟩))
    (fun _ hx => Or.inr (Or.inr ⟨hx.1, by unfold inSpanNat at hx; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩))
    (fun _ hx => Or.inr (Or.inr ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩))).2 sClk shortfall sRef (by omega) hClkHi hSettle
  have hRefHi : sRef.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSRefSp.2.2.1 hClkHi
  have hRefCpi : sRef.cpiHandler = s.cpiHandler := hSRefSp.1.trans ((cfs_getClockSlot (R := fun _ => False)).2 s s.slot sClk (by omega) hSpHi hClk).1
  have hRefOut : ∀ a : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a → sRef.mem a = s.mem a := fun a ha hND hNM hNP =>
    (hSRefSp.2.2.2.2 a (by omega) (fun h => h.elim hND (fun h2 => h2.elim hNM hNP))).trans (hMClk a (by omega) id)
  obtain ⟨_, p1, hp1, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hp1).2; subst p1
  obtain ⟨_, p2, hp2, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hp2).2; subst p2
  obtain ⟨_, p3, hp3, k⟩ := bind_ok_elim k
  obtain ⟨_, p4, hp4, k⟩ := bind_ok_elim k
  obtain ⟨_, p5, hp5, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hp5).2; subst p5
  obtain ⟨_, p6, hp6, k⟩ := bind_ok_elim k
  have hSM : STACK_MEM_HI.toNat + 64 ≤ ACC_MEM_LO.toNat := by decide
  have hU0 : (0 : UInt64).toNat = 0 := rfl; have hU8 : (8 : UInt64).toNat = 8 := rfl
  have hU40 : (40 : UInt64).toNat = 40 := rfl
  have hA8 : ((8 : UInt64) + 7 &&& 18446744073709551608).toNat = 8 := by decide
  have hA40 : ((40 : UInt64) + 7 &&& 18446744073709551608).toNat = 40 := by decide
  have hCfsR5 := (cfs_stackAlloc (R := fun _ => False) 8).2 sRef mktArr r5 (by omega) hRefHi hr5
  have hMaLo : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat := by unfold stackAlloc rawStackAlloc at hr5; cases hr5; rw [u64_sub_toNat_noWrap (by omega)]; omega
  have hCfsR6 := (cfs_storeU64_stack (R := fun _ => False) (v := mkt) (by omega)).2 r5 () r6 (by omega) (Nat.le_trans hCfsR5.2.2.1 hRefHi) hr6
  have hCfsR8 := (cfs_stackAlloc (R := fun _ => False) 40).2 r6 freshCtx r8 (by omega) (Nat.le_trans hCfsR6.2.2.1 (Nat.le_trans hCfsR5.2.2.1 hRefHi)) hr8
  have hFcLo : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by unfold stackAlloc rawStackAlloc at hr8; cases hr8; rw [u64_sub_toNat_noWrap (by omega)]; have := Nat.le_trans hCfsR6.2.2.1 (Nat.le_trans hCfsR5.2.2.1 hRefHi); omega
  have hCfsR9 := (cfs_storeU64_stack (R := fun _ => False) (v := progId) (by omega)).2 r8 () r9 (by omega) (Nat.le_trans hCfsR8.2.2.1 (Nat.le_trans hCfsR6.2.2.1 (Nat.le_trans hCfsR5.2.2.1 hRefHi))) hr9
  have hCfsR10 := (cfs_storeU64_stack (R := fun _ => False) (v := mktArr) (by have : (8 : UInt64).toNat = 8 := rfl; omega)).2 r9 () r10 (by omega) (Nat.le_trans hCfsR9.2.2.1 (Nat.le_trans hCfsR8.2.2.1 (Nat.le_trans hCfsR6.2.2.1 (Nat.le_trans hCfsR5.2.2.1 hRefHi)))) hr10
  have hCfsR11 := (cfs_storeU64_stack (R := fun _ => False) (v := 1) (by have : (16 : UInt64).toNat = 16 := rfl; omega)).2 r10 () r11 (by omega) (Nat.le_trans hCfsR10.2.2.1 (Nat.le_trans hCfsR9.2.2.1 (Nat.le_trans hCfsR8.2.2.1 (Nat.le_trans hCfsR6.2.2.1 (Nat.le_trans hCfsR5.2.2.1 hRefHi))))) hr11
  have hCfsR12 := (cfs_storeU64_stack (R := fun _ => False) (v := trailStart) (by have : (24 : UInt64).toNat = 24 := rfl; omega)).2 r11 () r12 (by omega) (Nat.le_trans hCfsR11.2.2.1 (Nat.le_trans hCfsR10.2.2.1 (Nat.le_trans hCfsR9.2.2.1 (Nat.le_trans hCfsR8.2.2.1 (Nat.le_trans hCfsR6.2.2.1 (Nat.le_trans hCfsR5.2.2.1 hRefHi)))))) hr12
  have hCfsR13 := (cfs_storeU64_stack (R := fun _ => False) (v := trailCnt) (by have : (32 : UInt64).toNat = 32 := rfl; omega)).2 r12 () r13 (by omega) (Nat.le_trans hCfsR12.2.2.1 (Nat.le_trans hCfsR11.2.2.1 (Nat.le_trans hCfsR10.2.2.1 (Nat.le_trans hCfsR9.2.2.1 (Nat.le_trans hCfsR8.2.2.1 (Nat.le_trans hCfsR6.2.2.1 (Nat.le_trans hCfsR5.2.2.1 hRefHi))))))) hr13
  have hR13Hi : r13.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hCfsR13.2.2.1 (Nat.le_trans hCfsR12.2.2.1 (Nat.le_trans hCfsR11.2.2.1 (Nat.le_trans hCfsR10.2.2.1 (Nat.le_trans hCfsR9.2.2.1 (Nat.le_trans hCfsR8.2.2.1 (Nat.le_trans hCfsR6.2.2.1 (Nat.le_trans hCfsR5.2.2.1 hRefHi)))))))
  have hR13Lo : 3600 ≤ r13.stackSp.toNat := by
    have : r13.stackSp = r8.stackSp := by rw [hsr13, hsr12, hsr11, hsr10, hsr9]; rfl
    have : r6.stackSp = r5.stackSp := by rw [hsr6]; rfl
    omega
  have hCfsR14 := (cfs_checkAllLegsFreshLoop (R := fun _ => False) _ _ _ false 8 0 (by decide)).2 r13 () r14 (by omega) hR13Hi hr14
  have hR14Hi : r14.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hCfsR14.2.2.1 hR13Hi
  have hCfsP3 := (cfs_mulDiv64 (R := fun _ => False) _ _ _).2 r14 _ p3 (by omega) hR14Hi hp3
  have hCfsP4 := (cfs_mulDiv64Ceil (R := fun _ => False) _ _ _).2 p3 _ p4 (by omega) (Nat.le_trans hCfsP3.2.2.1 hR14Hi) hp4
  have hCfsP6 := (cfs_mulDiv64 (R := fun _ => False) _ _ _).2 p4 _ p6 (by omega) (Nat.le_trans hCfsP4.2.2.1 (Nat.le_trans hCfsP3.2.2.1 hR14Hi)) hp6
  have hP6Hi : p6.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hCfsP6.2.2.1 (Nat.le_trans hCfsP4.2.2.1 (Nat.le_trans hCfsP3.2.2.1 hR14Hi))
  have hUP6 : UserSecurity.AccMemUnchanged sRef p6 :=
    { memAbove := fun x hx => (hCfsP6.2.2.2.2 x (by omega) id).trans ((hCfsP4.2.2.2.2 x (by omega) id).trans ((hCfsP3.2.2.2.2 x (by omega) id).trans
        ((hCfsR14.2.2.2.2 x (by omega) id).trans ((hCfsR13.2.2.2.2 x (by omega) id).trans ((hCfsR12.2.2.2.2 x (by omega) id).trans
          ((hCfsR11.2.2.2.2 x (by omega) id).trans ((hCfsR10.2.2.2.2 x (by omega) id).trans ((hCfsR9.2.2.2.2 x (by omega) id).trans
            ((hCfsR8.2.2.2.2 x (by omega) id).trans ((hCfsR6.2.2.2.2 x (by omega) id).trans (hCfsR5.2.2.2.2 x (by omega) id))))))))))),
      cpiEq := hCfsP6.1.trans (hCfsP4.1.trans (hCfsP3.1.trans (hCfsR14.1.trans (hCfsR13.1.trans (hCfsR12.1.trans
        (hCfsR11.1.trans (hCfsR10.1.trans (hCfsR9.1.trans (hCfsR8.1.trans (hCfsR6.1.trans hCfsR5.1)))))))))),
      stackLe := UInt64.le_iff_toNat_le.mpr (Nat.le_trans hCfsP6.2.2.1 (Nat.le_trans hCfsP4.2.2.1 (Nat.le_trans hCfsP3.2.2.1 (Nat.le_trans hCfsR14.2.2.1
        (Nat.le_trans hCfsR13.2.2.1 (Nat.le_trans hCfsR12.2.2.1 (Nat.le_trans hCfsR11.2.2.1
          (Nat.le_trans hCfsR10.2.2.1 (Nat.le_trans hCfsR9.2.2.1 (Nat.le_trans hCfsR8.2.2.1
            (Nat.le_trans hCfsR6.2.2.1 hCfsR5.2.2.1))))))))))) }
  have h16o : PflOff.totalLockedMm.toNat = 16 := rfl; have h96o : LegOff.lockedMm.toNat = 96 := rfl
  have h16 := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := PflOff.totalLockedMm) (by have := hL.pHi; omega)
  have h96 := u64_add_toNat_noWrap (a := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) (b := LegOff.lockedMm) (by have := hL.pHi; omega)
  have hClkT : sClk.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) = s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (by rw [h16]; have := hL.pHi; omega) fun x hx => hMClk x (by unfold inSpan at hx; rw [h16] at hx; have := hL.pLo; omega) id
  have hClkL : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm) = s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm) :=
    readU64_eq_of_memEqRange (by rw [h96]; have := hL.pHi; omega) fun x hx => hMClk x (by unfold inSpan at hx; rw [h96] at hx; have := hL.pLo; omega) id
  rw [hClkT, hClkL] at hBalRef
  have hFinishAll : ∀ (stPre : SvmState) (lf0 rc0 rr0 : UInt64),
      lf0.toNat ≤ freeCap.toNat + legLock.toNat →
      UserSecurity.AccMemUnchanged sRef stPre →
      2000 ≤ stPre.stackSp.toNat → stPre.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (do
        if lf0 > 0 then
          let feeFree := if lf0 < freeCap then lf0 else freeCap
          let feeLock := lf0 - feeFree
          if feeFree > 0 then storeU64 (AccountView.dataPtr pfl) PflOff.capital (freeCap - feeFree)
          if feeLock > 0 then
            storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
            Program.subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
          Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital lf0
          Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance lf0
          let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          LeanSVM.CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda lf0 dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
        op12PostFeeProg n dex mkt pfl tokProg progId mode side mid slotIdx rc0 rr0 lf0 shortfall s.slot freshCtx) stPre = .ok () s' →
      (s'.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat +
        (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat =
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat +
        (s'.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
        s'.mem (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + UInt64.ofNat off) =
          s.mem (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + UInt64.ofNat off)) ∧
      ((if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) = 1 →
       ∃ (stPost : SvmState) (liqPfl liqOwner : AccountView),
         (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
           ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a →
           ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a →
           ¬ UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a →
           ¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE a →
           ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok) UserSecurity.SPL_TOKEN_SIZE a →
           stPost.mem a = s.mem a) ∧
         AccountView.nextCursor tokProg stPost = .ok liqPfl stPost ∧
         AccountView.nextCursor liqPfl stPost = .ok liqOwner stPost ∧
         stPost.mem (liqOwner + ABI.accIsSignerOffset) ≠ 0 ∧
         LeanSVM.Verify.readPubkey stPost (AccountView.keyPtr liqOwner) =
           LeanSVM.Verify.readPubkey stPost (AccountView.dataPtr liqPfl + PflOff.owner)) := fun stPre lf0 rc0 rr0 hLfLe hUPre' hLo' hHi' hRun => by
    obtain ⟨stPost, hFeeBlk', hPostBody⟩ := peel_liqFee_inline' hRun
    have ⟨hSpPostLo, hSpPostHi, hBalFee, hOthFee, hOutFee⟩ :=
      liqFeeDebitBlock_lock_balance_and_otherLegs hL hSlotLt hTokId hLtNeVp hRefCpi hRefOut hUPre'
        hLo' (by rw [hSMHiEq]; exact hHi') hLL hLfLe hTpBuf hTpD hTpM hTpP hSplLaw (fun _ => hTokDisj) hFeeBlk'
    have hOut5 : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok) UserSecurity.SPL_TOKEN_SIZE a →
        stPost.mem a = s.mem a := fun a h1 h2 h3 h4 h5 h6 => hOutFee a h1 h2 h3 h4 (fun _ => ⟨h5, h6⟩)
    have ⟨hBalPost, hOthPost, hTakeover⟩ :=
      op12_postFee_analysis hL hSlotLt hSpPostLo hSpPostHi (fun hm1 lp hNc => hMode1Disj (hModeEq.symm.trans hm1) stPost lp hOut5 hNc) hPostBody
    refine ⟨lock_balance_trans (lock_balance_trans hBalRef hBalFee) hBalPost, fun j hj hne off hoff => ?_, fun hm1 => ?_⟩
    · have ⟨_, _, hInP⟩ := other_leg_not_in_hdr_or_leg hL.pHi hSlotLt hj hne hoff
      exact (hOthPost j hj hne off hoff).trans ((hOthFee j hj hne off hoff).trans
        ((hOthRef j hj hne off hoff).trans (hMClk _ (by unfold inSpanNat at hInP; have := hL.pLo; omega) id)))
    · obtain ⟨liqPfl, liqOwner, hNc1, hNc2, hSig, hOwn⟩ := hTakeover (hModeEq.trans hm1)
      exact ⟨stPost, liqPfl, liqOwner, hOut5, hNc1, hNc2, hSig, hOwn⟩
  have hLfLeAv : ∀ (t : UInt64), (if t < av0 then t else av0).toNat ≤ freeCap.toNat + legLock.toNat := fun t => by
    by_cases hlt : t < av0
    · simp only [hlt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · simp only [hlt, ↓reduceIte]; omega
  by_cases hRem : (rawB0 - rcExpr) > 0
  · replace k := ite_true_exec hRem k
    obtain ⟨_, q1, hq1, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hq1).2; subst q1
    obtain ⟨_, q2, hq2, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hq2).2; subst q2
    obtain ⟨_, q3, hq3, k⟩ := bind_ok_elim k
    have ⟨hUq3, _, _⟩ := UserSecurity.mulDiv64_ok_accUnchanged (by omega) (by rw [hSMHiEq]; exact hP6Hi) hq3
    have hSpQ3 := UserSecurity.mulDiv64_stack_drop (by omega) hq3
    obtain ⟨_, q4, hq4, k⟩ := bind_ok_elim k
    have ⟨hCq4, _, hSpQ4Le, hSpQ4D, hMq4⟩ := (cfs_computeMarginWithFloor (R := fun _ => False) _ _ _ _).2 q3 _ q4 (by omega) (by rw [← hSMHiEq]; exact Nat.le_trans hUq3.stackLe (by rw [hSMHiEq]; exact hP6Hi)) hq4
    have hUq4 : UserSecurity.AccMemUnchanged q3 q4 :=
      { memAbove := fun a ha => hMq4 a (by omega) id, cpiEq := hCq4, stackLe := UInt64.le_iff_toNat_le.mpr hSpQ4Le }
    obtain ⟨_, q5, hq5, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure hq5; subst q5
    obtain ⟨_, q6, hq6, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hq6).2; subst q6
    exact hFinishAll q4 _ _ _ (hLfLeAv _) (hUP6.trans (hUq3.trans hUq4)) (by omega)
      (Nat.le_trans hSpQ4Le (by rw [← hSMHiEq]; exact Nat.le_trans hUq3.stackLe (by rw [hSMHiEq]; exact hP6Hi))) k
  · replace k := ite_false_exec hRem k
    exact hFinishAll p6 _ _ _ (hLfLeAv _) hUP6 (by omega) hP6Hi k

/-- **Compiled Op 13 (`handleClearDeadLeg`) Bounded Event Lemma**:
    Proves `status ∈ {STATUS_ACTIVE, STATUS_WINDDOWN}`, active leg `slotIdx < 8` on `mkt`,
    dead-side `oi = 0`, exact locked-MM conservation `L' + T = L + T'`, and other legs bit-identical! -/
theorem compiled_op13_bounded_clearDeadLeg {input : Ptr} {s s' : SvmState}
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleClearDeadLeg input s = .ok () s') :
    ∃ (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s ∧
      (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∨
       s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN) ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      (UserSecurity.ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
       ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat → (AccountView.keyPtr mkt).toNat + 32 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       let fData := AccountView.dataPtr pfl
       let lp := Program.legPtrAt fData slotIdx
       s.readU8 (lp + LegOff.active) ≠ 0 ∧
       LeanSVM.Verify.readPubkey s (lp + LegOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
       (s.readU8 (lp + LegOff.side) = SIDE_LONG → s.readU64 (mData + MktOff.oiLong) = 0) ∧
       (s.readU8 (lp + LegOff.side) ≠ SIDE_LONG → s.readU64 (mData + MktOff.oiShort) = 0) ∧
       (s'.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
         (s.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
       (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
         s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
           s.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off))) := by
  have hAccEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  unfold Program.handleClearDeadLeg at hCall
  obtain ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict3_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h4).1; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h5).1; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h6).1; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h7).1; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h8).1; subst s8
  obtain ⟨st, s9, h9, k⟩ := bind_ok_elim k; have ⟨hst, _⟩ := UserSecurity.loadU8_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨hStOk, _⟩ := UserSecurity.require_ok_elim h10; subst s10
  have hStDisj : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∨
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN := by
    rw [← hst]; rcases Bool.or_eq_true _ _ |>.mp hStOk with hA | hW
    · exact Or.inl (beq_iff_eq.mp hA)
    · exact Or.inr (beq_iff_eq.mp hW)
  obtain ⟨curSlot, a1, ha1, k⟩ := bind_ok_elim k
  have ⟨_, _, hSp1Le, hSp1D, hM1⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot a1 (by omega) hSpHi ha1
  obtain ⟨mid, a2, ha2, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure ha2).2; subst a2
  obtain ⟨slotIdx, a3, ha3, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha3; subst a3
  obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim ha4; subst a4
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have hActA1 := findLegLoop_active_ne_zero' _ mid slotIdx a1 ha3 hSlLt
  obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k; have ⟨_, hMkA1⟩ := requireKeyEq_ok ha5; subst a5
  obtain ⟨side, a6, ha6, k⟩ := bind_ok_elim k; have ⟨hSideA1, _⟩ := UserSecurity.loadU8_ok_pure ha6; subst a6
  obtain ⟨rawB, a7, ha7, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure ha7).2; subst a7
  obtain ⟨_, a8, ha8, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim ha8).2; subst a8
  obtain ⟨sf, sRef, hRef, k⟩ := bind_ok_elim k
  refine ⟨dex, mkt, pfl, ix, progId, slotIdx, h0, hStDisj, hSlLt, fun hL hMkLo hMkHi => ?_⟩
  let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  have hmEq : mData.toNat = (AccountView.dataPtr mkt).toNat := rfl
  have hfEq : fData.toNat = (AccountView.dataPtr pfl).toNat := rfl
  have hPLo' : ACC_MEM_LO.toNat ≤ fData.toNat := by have := hL.pLo; change UserSecurity.ACC_MEM_LO.toNat ≤ fData.toNat at this; omega
  have hPHi' : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hL.pHi
  have hMLo' : ACC_MEM_LO.toNat ≤ mData.toNat := by have := hL.mLo; change UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat at this; omega
  have hMHi' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hL.mHi
  have hLb : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hPHi' hSlLt
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hTLk16 : PflOff.totalLockedMm.toNat = 16 := rfl; have hL96 : LegOff.lockedMm.toNat = 96 := rfl
  have h16 := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by omega)
  have h96 := u64_add_toNat_noWrap (a := lp) (b := LegOff.lockedMm) (by omega)
  have hActS : s.readU8 (lp + LegOff.active) ≠ 0 := by
    change s.mem _ ≠ 0; rwa [← hM1 _ (by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; have := hL.pLo; omega) id]
  have hMkS : LeanSVM.Verify.readPubkey s (lp + LegOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := by
    have hOff := u64_add_toNat_noWrap (a := lp) (b := LegOff.market) (by have := hL.pHi; have : LegOff.market.toNat = 16 := rfl; omega)
    have h1' := ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) (by rw [hOff]; have := hL.pLo; omega)
      (by rw [hOff]; have := hL.pHi; have : LegOff.market.toNat = 16 := rfl; omega) (fun x hx _ => hM1 x hx id)
    exact h1'.symm.trans (hMkA1.symm.trans (ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) hMkLo hMkHi (fun x hx _ => hM1 x hx id)))
  have hSideS : side = s.readU8 (lp + LegOff.side) := by
    have h1l := u64_add_toNat_noWrap (a := lp) (b := LegOff.side) (by have := hL.pHi; have : LegOff.side.toNat = 1 := rfl; omega)
    exact hSideA1.trans (hM1 _ (by rw [h1l]; have := hL.pLo; omega) id)
  -- `settleAndRefreshLeg` does NOT touch `mData + oiLong (256)` or `mData + oiShort (264)` (its market write span is `< 248`)!
  let RRef : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat mData 248 x ∨
    inSpanNat fData PflOff.headerSize.toNat x ∨ inSpanNat lp PflOff.legStride.toNat x
  have ⟨_, _, hSpRefLe, hSpRefD, hMRef⟩ := (cfs_settleAndRefreshLeg_hl (R := RRef) false true (Nat.le_of_lt hL.dHi)
    (by have := hL.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hL.pHi hSlLt
    (fun _ hx => Or.inl hx) (fun _ hx => Or.inr (Or.inl hx)) (fun _ hx => Or.inr (Or.inr (Or.inl hx))) (fun _ hx => Or.inr (Or.inr (Or.inr hx)))).2 a1 sf sRef (by omega) (Nat.le_trans hSp1Le hSpHi) hRef
  have hRefHi : sRef.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSpRefLe (Nat.le_trans hSp1Le hSpHi)
  have hOiEq : ∀ (off : UInt64), 248 ≤ off.toNat → off.toNat + 8 ≤ MktOff.size.toNat →
      sRef.readU64 (mData + off) = s.readU64 (mData + off) := fun off hGe hLe => by
    have hAdd := u64_add_toNat_noWrap (a := mData) (b := off) (by have := hL.mHi; omega)
    refine readU64_eq_of_memEqRange (by rw [hAdd]; have := hL.mHi; omega) fun x hx => ?_
    unfold inSpan at hx; rw [hAdd] at hx; have : (8 : UInt64).toNat = 8 := rfl
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hL.mLo; omega
    have hNotR : ¬ RRef x := by
      rintro (hD | hMk | hH | hLg)
      · have hDM := hL.dm; unfold UserSecurity.spansDisjoint at hDM; unfold inSpanNat at hD; rcases hDM with d | d <;> omega
      · unfold inSpanNat at hMk; omega
      · have hMP := hL.mp; unfold UserSecurity.spansDisjoint at hMP; unfold inSpanNat at hH; rcases hMP with d | d <;> omega
      · have hMP := hL.mp; unfold UserSecurity.spansDisjoint at hMP; unfold inSpanNat at hLg; rcases hMP with d | d <;> omega
    exact (hMRef x hLo hNotR).trans (hM1 x hLo id)
  have ⟨hBalRef, hOthRef⟩ := settleAndRefreshLeg_lock_balance_and_otherLegs hL hSlLt (by omega) (Nat.le_trans hSp1Le hSpHi) hRef
  have hA1T : a1.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (by rw [h16]; have := hL.pHi; omega) fun x hx => hM1 x (by unfold inSpan at hx; rw [h16] at hx; have := hL.pLo; omega) id
  have hA1L : a1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
    readU64_eq_of_memEqRange (by rw [h96]; have := hL.pHi; omega) fun x hx => hM1 x (by unfold inSpan at hx; rw [h96] at hx; have := hL.pLo; omega) id
  rw [hA1T, hA1L] at hBalRef
  -- Join point after `if side == SIDE_LONG ... else ...`:
  have hTail13 : ∀ (stM : SvmState), 200 ≤ stM.stackSp.toNat → stM.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → stM.mem x = sRef.mem x) →
      (do
        storeU8 lp LegOff.side SIDE_FLAT
        storeU64 lp LegOff.rawBasis 0
        Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData slotIdx curSlot
        Program.freeLegIfEmpty fData slotIdx
        if (← loadU64 mData MktOff.rawBasisLong) == 0 && (← loadU64 mData MktOff.rawBasisShort) == 0 &&
           (← loadU64 mData MktOff.totalPosPnl) == 0 then
          storeU8 mData MktOff.deficitMode 0) stM = .ok () s' →
      (s'.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s.readU64 (lp + LegOff.lockedMm)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
        s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
          s.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) := by
    intro stM hMLoM hMHiM hPflSame kM
    obtain ⟨_, b1, hb1, kM⟩ := bind_ok_elim kM; have hsb1 := UserSecurity.storeU8_ok_pure hb1
    obtain ⟨_, b2, hb2, kM⟩ := bind_ok_elim kM; have hsb2 := UserSecurity.storeU64_ok_pure hb2
    obtain ⟨_, b3, hb3, kM⟩ := bind_ok_elim kM; have hsb3 := (UserSecurity.subU64At_ok_pure hb3).2
    obtain ⟨_, b4, hb4, kM⟩ := bind_ok_elim kM
    obtain ⟨_, b5, hb5, kM⟩ := bind_ok_elim kM
    -- Optional `storeU8 mData MktOff.deficitMode 0` only touches `mData` (disjoint from `fData`)!
    have hPflEnd : ∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → s'.mem x = b5.mem x := by
      have hNotM : ∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → ¬ UserSecurity.inSpan mData MktOff.size x := fun x hx hm => by
        have hMP := hL.mp; unfold UserSecurity.spansDisjoint at hMP; unfold inSpanNat at hx; unfold UserSecurity.inSpan at hm; rcases hMP with d | d <;> omega
      obtain ⟨rL, c1, hc1, kM⟩ := bind_ok_elim kM; have _ := (UserSecurity.loadU64_ok_pure hc1).2; subst c1
      by_cases h1 : (rL == 0) = true
      · simp only [h1, Bool.true_and] at kM
        obtain ⟨rS, c2, hc2, kM⟩ := bind_ok_elim kM; have _ := (UserSecurity.loadU64_ok_pure hc2).2; subst c2
        by_cases h2 : (rS == 0) = true
        · simp only [h2, Bool.true_and] at kM
          obtain ⟨tp, c3, hc3, kM⟩ := bind_ok_elim kM; have _ := (UserSecurity.loadU64_ok_pure hc3).2; subst c3
          by_cases h3 : (tp == 0) = true
          · replace kM := ite_true_exec h3 kM; have hs' := UserSecurity.storeU8_ok_pure kM
            intro x hx; rw [hs']; have h5 := u64_add_toNat_noWrap (a := mData) (b := MktOff.deficitMode) (by have := hL.mHi; have : MktOff.deficitMode.toNat = 5 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
            exact UserSecurity.mem_writeU8_other b5 _ x _ (fun heq => hNotM x hx ⟨by rw [heq, h5]; omega, by rw [heq, h5]; have : MktOff.deficitMode.toNat = 5 := rfl; have : MktOff.size.toNat = 416 := rfl; omega⟩)
          · replace kM := ite_false_exec h3 kM; cases kM; intro _ _; rfl
        · simp only [h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at kM; cases kM; intro _ _; rfl
      · simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at kM; cases kM; intro _ _; rfl
    have hB3Sp : b3.stackSp = stM.stackSp := by rw [hsb3, hsb2, hsb1]; rfl
    have hBal4 := syncLegMargins_lock_balance hPLo' hPHi' hSlLt (by rw [hB3Sp]; omega) (by rw [hB3Sp]; exact hMHiM) hb4
    have hBal5 := freeLegIfEmpty_lock_balance hPHi' hSlLt hb5
    have hSd1 : LegOff.side.toNat = 1 := rfl; have hRb48 : LegOff.rawBasis.toNat = 48 := rfl
    have h1l := u64_add_toNat_noWrap (a := lp) (b := LegOff.side) (by omega)
    have h48 := u64_add_toNat_noWrap (a := lp) (b := LegOff.rawBasis) (by omega)
    have hB3Pfl : ∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → b3.mem x = b2.mem x := fun x hx => by
      rw [hsb3]; exact UserSecurity.mem_writeU64_of_not_inSpan_base hMHi' (off := MktOff.activeLegs) (by decide)
        (fun hm => by have hMP := hL.mp; unfold UserSecurity.spansDisjoint at hMP; unfold inSpanNat at hx; unfold UserSecurity.inSpan at hm; rcases hMP with d | d <;> omega)
    have hB3T : b3.readU64 (fData + PflOff.totalLockedMm) = sRef.readU64 (fData + PflOff.totalLockedMm) := by
      refine (readU64_eq_of_memEqRange (by rw [h16]; omega) fun x hx => hB3Pfl x (by unfold inSpan at hx; unfold inSpanNat; rw [h16] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)).trans ?_
      rw [hsb2, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h48]; omega) (by rw [h16]; omega) (Or.inr (by omega)),
          hsb1, readU64_writeU8_disjoint _ _ _ _ (by rw [h16]; omega) (Or.inr (by omega))]
      exact readU64_eq_of_memEqRange (by rw [h16]; omega) fun x hx => hPflSame x (by unfold inSpan at hx; unfold inSpanNat; rw [h16] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hB3L : b3.readU64 (lp + LegOff.lockedMm) = sRef.readU64 (lp + LegOff.lockedMm) := by
      refine (readU64_eq_of_memEqRange (by rw [h96]; omega) fun x hx => hB3Pfl x (by unfold inSpan at hx; unfold inSpanNat; rw [h96] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)).trans ?_
      rw [hsb2, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h48]; omega) (by rw [h96]; omega) (Or.inl (by omega)),
          hsb1, readU64_writeU8_disjoint _ _ _ _ (by rw [h96]; omega) (Or.inl (by omega))]
      exact readU64_eq_of_memEqRange (by rw [h96]; omega) fun x hx => hPflSame x (by unfold inSpan at hx; unfold inSpanNat; rw [h96] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hEndT : s'.readU64 (fData + PflOff.totalLockedMm) = b5.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (by rw [h16]; omega) fun x hx => hPflEnd x (by unfold inSpan at hx; unfold inSpanNat; rw [h16] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hEndL : s'.readU64 (lp + LegOff.lockedMm) = b5.readU64 (lp + LegOff.lockedMm) :=
      readU64_eq_of_memEqRange (by rw [h96]; omega) fun x hx => hPflEnd x (by unfold inSpan at hx; unfold inSpanNat; rw [h96] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    rw [hB3T, hB3L] at hBal4
    have hBal := lock_balance_trans hBalRef (lock_balance_trans hBal4 hBal5)
    rw [← hEndT, ← hEndL] at hBal
    let RHL : UInt64 → Prop := fun x => inSpanNat fData PflOff.headerSize.toNat x ∨ inSpanNat lp PflOff.legStride.toNat x
    have ⟨_, _, hSp4Le, _, hM4⟩ := (cfs_syncLegMargins_hl (R := RHL) hPHi' hSlLt (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)).2 b3 () b4 (by rw [hB3Sp]; omega) (by rw [hB3Sp]; exact hMHiM) hb4
    have ⟨_, _, _, _, hM5⟩ := (cfs_freeLegIfEmpty_hl (R := RHL) hPHi' hSlLt (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)).2 b4 () b5 (Nat.zero_le _) (Nat.le_trans hSp4Le (by rw [hB3Sp]; exact hMHiM)) hb5
    refine ⟨hBal, fun j hj hne off hoff => ?_⟩
    have ⟨hNH, hNL, hInP⟩ := other_leg_not_in_hdr_or_leg hPHi' hSlLt hj hne hoff
    have hLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off).toNat := by unfold inSpanNat at hInP; omega
    rw [hPflEnd _ hInP, hM5 _ hLo (fun h => h.elim hNH hNL), hM4 _ hLo (fun h => h.elim hNH hNL), hB3Pfl _ hInP,
        hsb2, UserSecurity.mem_writeU64_outside_pure b1 _ _ _ (by rw [h48]; omega) (fun ⟨ha, hb⟩ => hNL ⟨by dsimp only [lp] at h48 hLb ⊢; rw [h48] at ha; omega, by dsimp only [lp] at h48 hLb ⊢; rw [h48] at hb; omega⟩),
        hsb1, UserSecurity.mem_writeU8_other stM _ _ _ (fun heq => hNL ⟨by dsimp only [lp] at h1l hLb ⊢; rw [heq, h1l]; omega, by dsimp only [lp] at h1l hLb ⊢; rw [heq, h1l]; omega⟩),
        hPflSame _ hInP, hOthRef j hj hne off hoff, hM1 _ hLo id]
  have hPflNotM : ∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x := fun x hx hm => by
    have hMP := hL.mp; unfold UserSecurity.spansDisjoint at hMP; unfold inSpanNat at hx hm; rcases hMP with d | d <;> omega
  by_cases hLong : (side == SIDE_LONG) = true
  · replace k := ite_true_exec hLong k
    obtain ⟨oiL, m1, hm1, k⟩ := bind_ok_elim k; have ⟨hOiL, _⟩ := UserSecurity.loadU64_ok_pure hm1; subst m1
    obtain ⟨_, m2, hm2, k⟩ := bind_ok_elim k; have ⟨hOiZ, _⟩ := UserSecurity.require_ok_elim hm2; subst m2
    obtain ⟨_, m3, hm3, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hm3).2; subst m3
    obtain ⟨_, m4, hm4, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedSub64_ok_pure hm4; subst m4
    obtain ⟨_, m5, hm5, k⟩ := bind_ok_elim k
    have ⟨_, _, hSm5, hDm5, hMm5⟩ := (cfs_storeU64_in (R := fun x => inSpanNat mData MktOff.size.toNat x) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => hx)).2 sRef () m5 (Nat.zero_le _) hRefHi hm5
    obtain ⟨_, m6, hm6, k⟩ := bind_ok_elim k
    have ⟨_, _, hSm6, hDm6, hMm6⟩ := (cfs_deriveAdlU64 (R := fun x => inSpanNat mData MktOff.size.toNat x) _ _).2 m5 _ m6 (by omega) (Nat.le_trans hSm5 hRefHi) hm6
    obtain ⟨_, m7, hm7, k⟩ := bind_ok_elim k
    have ⟨_, _, hSm7, hDm7, hMm7⟩ := (cfs_storeU64_in (R := fun x => inSpanNat mData MktOff.size.toNat x) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => hx)).2 m6 () m7 (Nat.zero_le _) (Nat.le_trans hSm6 (Nat.le_trans hSm5 hRefHi)) hm7
    have hOiL0 : s.readU64 (mData + MktOff.oiLong) = 0 := by
      rw [← hOiEq MktOff.oiLong (by decide) (by decide), ← hOiL]; exact beq_iff_eq.mp hOiZ
    have hSideLong : s.readU8 (lp + LegOff.side) = SIDE_LONG := hSideS.symm.trans (beq_iff_eq.mp hLong)
    have ⟨hBal, hOth⟩ := hTail13 m7 (by omega) (Nat.le_trans hSm7 (Nat.le_trans hSm6 (Nat.le_trans hSm5 hRefHi)))
      (fun x hx => (hMm7 x (by unfold inSpanNat at hx; have := hL.pLo; omega) (hPflNotM x hx)).trans
        ((hMm6 x (by unfold inSpanNat at hx; have := hL.pLo; omega) (hPflNotM x hx)).trans
          (hMm5 x (by unfold inSpanNat at hx; have := hL.pLo; omega) (hPflNotM x hx)))) k
    exact ⟨hActS, hMkS, fun _ => hOiL0, fun hne => absurd hSideLong hne, hBal, hOth⟩
  · replace k := ite_false_exec hLong k
    obtain ⟨oiS, m1, hm1, k⟩ := bind_ok_elim k; have ⟨hOiS, _⟩ := UserSecurity.loadU64_ok_pure hm1; subst m1
    obtain ⟨_, m2, hm2, k⟩ := bind_ok_elim k; have ⟨hOiZ, _⟩ := UserSecurity.require_ok_elim hm2; subst m2
    obtain ⟨_, m3, hm3, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hm3).2; subst m3
    obtain ⟨_, m4, hm4, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedSub64_ok_pure hm4; subst m4
    obtain ⟨_, m5, hm5, k⟩ := bind_ok_elim k
    have ⟨_, _, hSm5, hDm5, hMm5⟩ := (cfs_storeU64_in (R := fun x => inSpanNat mData MktOff.size.toNat x) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => hx)).2 sRef () m5 (Nat.zero_le _) hRefHi hm5
    obtain ⟨_, m6, hm6, k⟩ := bind_ok_elim k
    have ⟨_, _, hSm6, hDm6, hMm6⟩ := (cfs_deriveAdlU64 (R := fun x => inSpanNat mData MktOff.size.toNat x) _ _).2 m5 _ m6 (by omega) (Nat.le_trans hSm5 hRefHi) hm6
    obtain ⟨_, m7, hm7, k⟩ := bind_ok_elim k
    have ⟨_, _, hSm7, hDm7, hMm7⟩ := (cfs_storeU64_in (R := fun x => inSpanNat mData MktOff.size.toNat x) (sz := MktOff.size.toNat) (Nat.le_of_lt hL.mHi) (by decide) (fun _ hx => hx)).2 m6 () m7 (Nat.zero_le _) (Nat.le_trans hSm6 (Nat.le_trans hSm5 hRefHi)) hm7
    have hOiS0 : s.readU64 (mData + MktOff.oiShort) = 0 := by
      rw [← hOiEq MktOff.oiShort (by decide) (by decide), ← hOiS]; exact beq_iff_eq.mp hOiZ
    have hSideNeLong : s.readU8 (lp + LegOff.side) ≠ SIDE_LONG := fun h => hLong (beq_iff_eq.mpr (hSideS.trans h))
    have ⟨hBal, hOth⟩ := hTail13 m7 (by omega) (Nat.le_trans hSm7 (Nat.le_trans hSm6 (Nat.le_trans hSm5 hRefHi)))
      (fun x hx => (hMm7 x (by unfold inSpanNat at hx; have := hL.pLo; omega) (hPflNotM x hx)).trans
        ((hMm6 x (by unfold inSpanNat at hx; have := hL.pLo; omega) (hPflNotM x hx)).trans
          (hMm5 x (by unfold inSpanNat at hx; have := hL.pLo; omega) (hPflNotM x hx)))) k
    exact ⟨hActS, hMkS, fun h => absurd h hSideNeLong, fun _ => hOiS0, hBal, hOth⟩

/-- **Compiled Op 15 (`handleForceClosePair`) Bounded Event Lemma**:
    Proves `status = STATUS_WINDDOWN`, `windDownSlot + exitWindow ≤ s.slot`, active legs
    `slotL`, `slotS < 8` on `mkt`, AND for BOTH `pflL` and `pflS`: exact locked-MM conservation
    `L' + T = L + T'` (P1 firewall) and 100% byte-identity of all other 7 legs! -/
theorem compiled_op15_bounded_forceClosePair {input : Ptr} {s s' : SvmState}
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleForceClosePair input s = .ok () s') :
    ∃ (dex mkt pflL pflS : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotL slotS : UInt64),
      parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
      slotL.toNat < MAX_LEGS.toNat ∧ slotS.toNat < MAX_LEGS.toNat ∧
      (UserSecurity.ValidLayout2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) →
       ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat → (AccountView.keyPtr mkt).toNat + 32 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       let fLData := AccountView.dataPtr pflL; let fSData := AccountView.dataPtr pflS
       let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
       (s.readU64 (mData + MktOff.windDownSlot)).toNat + (s.readU64 (mData + MktOff.exitWindow)).toNat ≤ s.slot.toNat ∧
       s.readU8 (lpL + LegOff.active) ≠ 0 ∧
       LeanSVM.Verify.readPubkey s (lpL + LegOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
       s.readU8 (lpS + LegOff.active) ≠ 0 ∧
       LeanSVM.Verify.readPubkey s (lpS + LegOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
       (s'.readU64 (lpL + LegOff.lockedMm)).toNat + (s.readU64 (fLData + PflOff.totalLockedMm)).toNat =
         (s.readU64 (lpL + LegOff.lockedMm)).toNat + (s'.readU64 (fLData + PflOff.totalLockedMm)).toNat ∧
       (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotL.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
         s'.mem (Program.legPtrAt fLData (UInt64.ofNat j) + UInt64.ofNat off) =
           s.mem (Program.legPtrAt fLData (UInt64.ofNat j) + UInt64.ofNat off)) ∧
       (s'.readU64 (lpS + LegOff.lockedMm)).toNat + (s.readU64 (fSData + PflOff.totalLockedMm)).toNat =
         (s.readU64 (lpS + LegOff.lockedMm)).toNat + (s'.readU64 (fSData + PflOff.totalLockedMm)).toNat ∧
       (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotS.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
         s'.mem (Program.legPtrAt fSData (UInt64.ofNat j) + UInt64.ofNat off) =
           s.mem (Program.legPtrAt fSData (UInt64.ofNat j) + UInt64.ofNat off))) := by
  have hAccEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  have hSMHiEq : UserSecurity.STACK_MEM_HI.toNat = STACK_MEM_HI.toNat := rfl
  unfold Program.handleForceClosePair at hCall
  obtain ⟨⟨dex, mkt, pflL, pflS, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict4_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyNe_ok_pure h5).1; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h6).1; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h7).1; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h8).1; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h9).1; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h10).1; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h11).1; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h12).1; subst s12
  obtain ⟨st, s13, h13, k⟩ := bind_ok_elim k; have ⟨hst, _⟩ := UserSecurity.loadU8_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨hStOk, _⟩ := UserSecurity.require_ok_elim h14; subst s14
  have hStWD : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN := by rw [← hst]; exact beq_iff_eq.mp hStOk
  obtain ⟨curSlot, a1, ha1, k⟩ := bind_ok_elim k
  have ⟨_, _, hSp1Le, hSp1D, hM1⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot a1 (by omega) hSpHi ha1
  have hCurSlot : curSlot = s.slot := (UserSecurity.getClockSlot_ok_accUnchanged (by omega) (by rw [hSMHiEq]; exact hSpHi) ha1).2
  obtain ⟨wdSlot, a2, ha2, k⟩ := bind_ok_elim k; have ⟨hWd, _⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
  obtain ⟨exWin, a3, ha3, k⟩ := bind_ok_elim k; have ⟨hEx, _⟩ := UserSecurity.loadU64_ok_pure ha3; subst a3
  obtain ⟨unlk, a4, ha4, k⟩ := bind_ok_elim k; have ⟨_, hUnlkN, _, _⟩ := UserSecurity.checkedAdd64_ok_pure ha4; subst a4
  obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k; have ⟨hGeB, _⟩ := UserSecurity.require_ok_elim ha5; subst a5
  have hGeN : wdSlot.toNat + exWin.toNat ≤ s.slot.toNat := by
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB); rw [hCurSlot] at this; omega
  obtain ⟨mid, a6, ha6, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure ha6).2; subst a6
  obtain ⟨slotL, a7, ha7, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha7; subst a7
  obtain ⟨slotS, a8, ha8, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha8; subst a8
  obtain ⟨_, a9, ha9, k⟩ := bind_ok_elim k; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim ha9; subst a9
  rcases Bool.and_eq_true _ _ |>.mp hSlB with ⟨hLB, hSB⟩
  have hLLt : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLB)
  have hSLt : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSB)
  have hActLA1 := findLegLoop_active_ne_zero' _ mid slotL a1 ha7 hLLt
  have hActSA1 := findLegLoop_active_ne_zero' _ mid slotS a1 ha8 hSLt
  obtain ⟨_, a10, ha10, k⟩ := bind_ok_elim k; have ⟨_, hMkL⟩ := requireKeyEq_ok ha10; subst a10
  obtain ⟨_, a11, ha11, k⟩ := bind_ok_elim k; have ⟨_, hMkS⟩ := requireKeyEq_ok ha11; subst a11
  obtain ⟨_, a12, ha12, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU8_ok_pure ha12).2; subst a12
  obtain ⟨_, a13, ha13, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU8_ok_pure ha13).2; subst a13
  obtain ⟨_, a14, ha14, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim ha14).2; subst a14
  refine ⟨dex, mkt, pflL, pflS, ix, progId, slotL, slotS, h0, hStWD, hLLt, hSLt, fun hL2 hMkLo hMkHi => ?_⟩
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
  let fLData := AccountView.dataPtr pflL; let fSData := AccountView.dataPtr pflS
  let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
  have hdEq : dData.toNat = (AccountView.dataPtr dex).toNat := rfl
  have hmEq : mData.toNat = (AccountView.dataPtr mkt).toNat := rfl
  have hfLEq : fLData.toNat = (AccountView.dataPtr pflL).toNat := rfl
  have hfSEq : fSData.toNat = (AccountView.dataPtr pflS).toNat := rfl
  have hMLo' : ACC_MEM_LO.toNat ≤ mData.toNat := by have := hL2.l1.mLo; change UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat at this; omega
  have hMHi' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hL2.l1.mHi
  have hPLoL : ACC_MEM_LO.toNat ≤ fLData.toNat := by have := hL2.l1.pLo; change UserSecurity.ACC_MEM_LO.toNat ≤ fLData.toNat at this; omega
  have hPHiL : fLData.toNat + PflOff.size.toNat < 2 ^ 64 := hL2.l1.pHi
  have hPLoS : ACC_MEM_LO.toNat ≤ fSData.toNat := by have := hL2.l2.pLo; change UserSecurity.ACC_MEM_LO.toNat ≤ fSData.toNat at this; omega
  have hPHiS : fSData.toNat + PflOff.size.toNat < 2 ^ 64 := hL2.l2.pHi
  have hDHi' : dData.toNat + DexOff.size.toNat < 2 ^ 64 := hL2.l1.dHi
  have hL1L : UserSecurity.ValidLayout1 dData mData fLData := hL2.l1
  have hL1S : UserSecurity.ValidLayout1 dData mData fSData := hL2.l2
  have hWdEq : wdSlot = s.readU64 (mData + MktOff.windDownSlot) := by
    have h128 := u64_add_toNat_noWrap (a := mData) (b := MktOff.windDownSlot) (by have : MktOff.windDownSlot.toNat = 128 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    exact hWd.trans (readU64_eq_of_memEqRange (by rw [h128]; have : MktOff.windDownSlot.toNat = 128 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) fun x hx => hM1 x (by unfold inSpan at hx; rw [h128] at hx; omega) id)
  have hExEq : exWin = s.readU64 (mData + MktOff.exitWindow) := by
    have h136 := u64_add_toNat_noWrap (a := mData) (b := MktOff.exitWindow) (by have : MktOff.exitWindow.toNat = 136 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    exact hEx.trans (readU64_eq_of_memEqRange (by rw [h136]; have : MktOff.exitWindow.toNat = 136 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) fun x hx => hM1 x (by unfold inSpan at hx; rw [h136] at hx; omega) id)
  have hLiftActMk : ∀ (fD sl : UInt64), (UserSecurity.ACC_MEM_LO.toNat ≤ fD.toNat) → (fD.toNat + PflOff.size.toNat < 2 ^ 64) → sl.toNat < MAX_LEGS.toNat →
      a1.readU8 (Program.legPtrAt fD sl + LegOff.active) ≠ 0 →
      LeanSVM.Verify.readPubkey a1 (AccountView.keyPtr mkt) = LeanSVM.Verify.readPubkey a1 (Program.legPtrAt fD sl + LegOff.market) →
      s.readU8 (Program.legPtrAt fD sl + LegOff.active) ≠ 0 ∧
      LeanSVM.Verify.readPubkey s (Program.legPtrAt fD sl + LegOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := fun fD sl hFLo hFHi hSl hAct hMk => by
    have hLb := legPtrAt_toNat hFHi hSl
    have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
    have hOff := u64_add_toNat_noWrap (a := Program.legPtrAt fD sl) (b := LegOff.market) (by have : LegOff.market.toNat = 16 := rfl; omega)
    exact ⟨by change s.mem _ ≠ 0; rwa [← hM1 _ (by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; omega) id],
      (ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) (by rw [hOff]; omega) (by rw [hOff]; have : LegOff.market.toNat = 16 := rfl; omega) (fun x hx _ => hM1 x hx id)).symm.trans
        (hMk.symm.trans (ChainLift.readPubkey_eq_of_mem_agree (s1 := a1) (s2 := s) hMkLo hMkHi (fun x hx _ => hM1 x hx id)))⟩
  have ⟨hActLS, hMkLS⟩ := hLiftActMk fLData slotL hL2.l1.pLo hL2.l1.pHi hLLt hActLA1 hMkL
  have ⟨hActSS, hMkSS⟩ := hLiftActMk fSData slotS hL2.l2.pLo hL2.l2.pHi hSLt hActSA1 hMkS
  -- Peel both `settleAndRefreshLeg`s, the middle market-only updates, the leg rawBasis/side stores, `syncLegMargins` x2, `freeLegIfEmpty` x2, deficitMode, log64!
  obtain ⟨sfL, b1, hb1, k⟩ := bind_ok_elim k
  obtain ⟨sfS, b2, hb2, k⟩ := bind_ok_elim k
  have hA1Hi : a1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp1Le hSpHi
  have ⟨hBalL1, hOthL1⟩ := settleAndRefreshLeg_lock_balance_and_otherLegs hL1L hLLt (by omega) hA1Hi hb1
  let RL' : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x ∨ inSpanNat fLData PflOff.size.toNat x
  have ⟨_, _, hSpB1Le, hSpB1D, hMB1⟩ := (cfs_settleAndRefreshLeg_in (R := RL') false true (Nat.le_of_lt hL2.l1.dHi)
    (by have := hL2.l1.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hL2.l1.pHi hLLt
    (fun _ hx => Or.inl hx) (fun _ hx => Or.inr (Or.inl (by unfold inSpanNat at hx ⊢; have : MktOff.size.toNat = 416 := rfl; omega))) (fun _ hx => Or.inr (Or.inr hx))).2 a1 sfL b1 (by omega) hA1Hi hb1
  have hB1S : ∀ x : UInt64, inSpanNat fSData PflOff.size.toNat x → b1.mem x = a1.mem x := fun x hx => by
    apply hMB1 x (by unfold inSpanNat at hx; omega)
    rintro (hD | hMk | hPL)
    · have := hL2.l2.dp; unfold UserSecurity.spansDisjoint at this; unfold inSpanNat at hx hD; rcases this with d | d <;> omega
    · have := hL2.l2.mp; unfold UserSecurity.spansDisjoint at this; unfold inSpanNat at hx hMk; rcases this with d | d <;> omega
    · have := hL2.p12; unfold UserSecurity.spansDisjoint at this; unfold inSpanNat at hx hPL; rcases this with d | d <;> omega
  have hB1Hi : b1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSpB1Le hA1Hi
  have ⟨hBalS1, hOthS1⟩ := settleAndRefreshLeg_lock_balance_and_otherLegs hL1S hSLt (by omega) hB1Hi hb2
  have ⟨hB2Hi, hB2Drop, hB2L⟩ : b2.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ b1.stackSp.toNat - 56 ≤ b2.stackSp.toNat ∧
      (∀ x : UInt64, inSpanNat fLData PflOff.size.toNat x → b2.mem x = b1.mem x) := by
    let RS' : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x ∨ inSpanNat fSData PflOff.size.toNat x
    have ⟨_, _, hLe, hDr, hM⟩ := (cfs_settleAndRefreshLeg_in (R := RS') false true (Nat.le_of_lt hL2.l1.dHi)
      (by have := hL2.l1.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hL2.l2.pHi hSLt
      (fun _ hx => Or.inl hx) (fun _ hx => Or.inr (Or.inl (by unfold inSpanNat at hx ⊢; have : MktOff.size.toNat = 416 := rfl; omega))) (fun _ hx => Or.inr (Or.inr hx))).2 b1 sfS b2 (by omega) hB1Hi hb2
    refine ⟨Nat.le_trans hLe hB1Hi, by omega, fun x hx => hM x (by unfold inSpanNat at hx; omega) ?_⟩
    rintro (hD | hMk | hPS)
    · have := hL2.l1.dp; unfold UserSecurity.spansDisjoint at this; unfold inSpanNat at hx hD; rcases this with d | d <;> omega
    · have := hL2.l1.mp; unfold UserSecurity.spansDisjoint at this; unfold inSpanNat at hx hMk; rcases this with d | d <;> omega
    · have := hL2.p12; unfold UserSecurity.spansDisjoint at this; unfold inSpanNat at hx hPS; rcases this with d | d <;> omega
  -- Next block (lines 2086–2120) writes ONLY to `mData` (disjoint from BOTH `fLData` and `fSData`)!
  let RM : UInt64 → Prop := fun x => inSpanNat mData MktOff.size.toNat x
  have hMidM : ∃ (rLegL rLegS redL redS rMktL' rMktS' midQ oiL' : UInt64) (bMid : SvmState),
      200 ≤ bMid.stackSp.toNat ∧ bMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ RM x → bMid.mem x = b2.mem x) ∧
      (do
        let rLegL' := rLegL - redL
        let rLegS' := rLegS - redS
        storeU64 lpL LegOff.rawBasis rLegL'
        storeU64 lpS LegOff.rawBasis rLegS'
        if rLegL' == 0 then
          storeU8 lpL LegOff.side SIDE_FLAT
          Program.subU64At mData MktOff.activeLegs 1
        if rLegS' == 0 then
          storeU8 lpS LegOff.side SIDE_FLAT
          Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fLData slotL curSlot
        Program.syncLegMargins mData fSData slotS curSlot
        Program.freeLegIfEmpty fLData slotL
        Program.freeLegIfEmpty fSData slotS
        if rMktL' == 0 && rMktS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then
          storeU8 mData MktOff.deficitMode 0
        log64 EvtTag.forceClose mid midQ oiL' curSlot) bMid = .ok () s' := by
    obtain ⟨rLegL, c1, hc1, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hc1).2; subst c1
    obtain ⟨rLegS, c2, hc2, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hc2).2; subst c2
    obtain ⟨_, c3, hc3, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hc3).2; subst c3
    obtain ⟨_, c4, hc4, k⟩ := bind_ok_elim k; have ⟨_, _, hSc4, hDc4, hMc4⟩ := (cfs_legEffectiveQty (R := RM) _ _).2 b2 _ c4 (by omega) hB2Hi hc4
    obtain ⟨_, c5, hc5, k⟩ := bind_ok_elim k; have ⟨_, _, hSc5, hDc5, hMc5⟩ := (cfs_legEffectiveQty (R := RM) _ _).2 c4 _ c5 (by omega) (Nat.le_trans hSc4 hB2Hi) hc5
    obtain ⟨_, c6, hc6, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hc6).2; subst c6
    obtain ⟨_, c7, hc7, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hc7).2; subst c7
    obtain ⟨_, c8, hc8, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hc8).2; subst c8
    obtain ⟨_, c9, hc9, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hc9).2; subst c9
    obtain ⟨_, c10, hc10, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure hc10).2; subst c10
    obtain ⟨redL, c11, hc11, k⟩ := bind_ok_elim k; have ⟨_, _, hSc11, hDc11, hMc11⟩ := (cfs_proportionalRawRedU64 (R := RM) _ _ _ _).2 c5 redL c11 (by omega) (Nat.le_trans hSc5 (Nat.le_trans hSc4 hB2Hi)) hc11
    obtain ⟨redS, c12, hc12, k⟩ := bind_ok_elim k; have ⟨_, _, hSc12, hDc12, hMc12⟩ := (cfs_proportionalRawRedU64 (R := RM) _ _ _ _).2 c11 redS c12 (by omega) (Nat.le_trans hSc11 (Nat.le_trans hSc5 (Nat.le_trans hSc4 hB2Hi))) hc12
    obtain ⟨_, c13, hc13, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hc13).2; subst c13
    obtain ⟨_, c14, hc14, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim hc14).2; subst c14
    have hC12Hi : c12.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSc12 (Nat.le_trans hSc11 (Nat.le_trans hSc5 (Nat.le_trans hSc4 hB2Hi)))
    obtain ⟨_, d1, hd1, k⟩ := bind_ok_elim k; have ⟨_, _, hSd1, hDd1, hMd1⟩ := (cfs_storeU64_in (R := RM) (sz := MktOff.size.toNat) (Nat.le_of_lt hL2.l1.mHi) (by decide) (fun _ hx => hx)).2 c12 () d1 (Nat.zero_le _) hC12Hi hd1
    obtain ⟨_, d2, hd2, k⟩ := bind_ok_elim k; have ⟨_, _, hSd2, hDd2, hMd2⟩ := (cfs_storeU64_in (R := RM) (sz := MktOff.size.toNat) (Nat.le_of_lt hL2.l1.mHi) (by decide) (fun _ hx => hx)).2 d1 () d2 (Nat.zero_le _) (Nat.le_trans hSd1 hC12Hi) hd2
    obtain ⟨_, d3, hd3, k⟩ := bind_ok_elim k; have ⟨_, _, hSd3, hDd3, hMd3⟩ := (cfs_storeU64_in (R := RM) (sz := MktOff.size.toNat) (Nat.le_of_lt hL2.l1.mHi) (by decide) (fun _ hx => hx)).2 d2 () d3 (Nat.zero_le _) (Nat.le_trans hSd2 (Nat.le_trans hSd1 hC12Hi)) hd3
    obtain ⟨_, d4, hd4, k⟩ := bind_ok_elim k; have ⟨_, _, hSd4, hDd4, hMd4⟩ := (cfs_storeU64_in (R := RM) (sz := MktOff.size.toNat) (Nat.le_of_lt hL2.l1.mHi) (by decide) (fun _ hx => hx)).2 d3 () d4 (Nat.zero_le _) (Nat.le_trans hSd3 (Nat.le_trans hSd2 (Nat.le_trans hSd1 hC12Hi))) hd4
    obtain ⟨_, d5, hd5, k⟩ := bind_ok_elim k; have ⟨_, _, hSd5, hDd5, hMd5⟩ := (cfs_deriveAdlU64 (R := RM) _ _).2 d4 _ d5 (by omega) (Nat.le_trans hSd4 (Nat.le_trans hSd3 (Nat.le_trans hSd2 (Nat.le_trans hSd1 hC12Hi)))) hd5
    obtain ⟨_, d6, hd6, k⟩ := bind_ok_elim k; have ⟨_, _, hSd6, hDd6, hMd6⟩ := (cfs_storeU64_in (R := RM) (sz := MktOff.size.toNat) (Nat.le_of_lt hL2.l1.mHi) (by decide) (fun _ hx => hx)).2 d5 () d6 (Nat.zero_le _) (Nat.le_trans hSd5 (Nat.le_trans hSd4 (Nat.le_trans hSd3 (Nat.le_trans hSd2 (Nat.le_trans hSd1 hC12Hi))))) hd6
    obtain ⟨_, d7, hd7, k⟩ := bind_ok_elim k; have ⟨_, _, hSd7, hDd7, hMd7⟩ := (cfs_deriveAdlU64 (R := RM) _ _).2 d6 _ d7 (by omega) (Nat.le_trans hSd6 (Nat.le_trans hSd5 (Nat.le_trans hSd4 (Nat.le_trans hSd3 (Nat.le_trans hSd2 (Nat.le_trans hSd1 hC12Hi)))))) hd7
    obtain ⟨_, d8, hd8, k⟩ := bind_ok_elim k; have ⟨_, _, hSd8, hDd8, hMd8⟩ := (cfs_storeU64_in (R := RM) (sz := MktOff.size.toNat) (Nat.le_of_lt hL2.l1.mHi) (by decide) (fun _ hx => hx)).2 d7 () d8 (Nat.zero_le _) (Nat.le_trans hSd7 (Nat.le_trans hSd6 (Nat.le_trans hSd5 (Nat.le_trans hSd4 (Nat.le_trans hSd3 (Nat.le_trans hSd2 (Nat.le_trans hSd1 hC12Hi))))))) hd8
    exact ⟨rLegL, rLegS, redL, redS, _, _, _, _, d8, by omega,
      Nat.le_trans hSd8 (Nat.le_trans hSd7 (Nat.le_trans hSd6 (Nat.le_trans hSd5 (Nat.le_trans hSd4 (Nat.le_trans hSd3 (Nat.le_trans hSd2 (Nat.le_trans hSd1 hC12Hi))))))),
      fun x hx hNR => (hMd8 x hx hNR).trans ((hMd7 x hx hNR).trans ((hMd6 x hx hNR).trans ((hMd5 x hx hNR).trans
        ((hMd4 x hx hNR).trans ((hMd3 x hx hNR).trans ((hMd2 x hx hNR).trans ((hMd1 x hx hNR).trans
          ((hMc12 x hx hNR).trans ((hMc11 x hx hNR).trans ((hMc5 x hx hNR).trans (hMc4 x hx hNR))))))))))), k⟩
  obtain ⟨rLegL, rLegS, redL, redS, rMktL', rMktS', midQ, oiL', bMid, hMidLo, hMidHi, hMidMem, kTail⟩ := hMidM
  -- Peel `storeU64 lpL/lpS rawBasis`, optional `side=FLAT + activeLegs`, `syncLegMargins` x2, `freeLegIfEmpty` x2, optional `deficitMode`, `log64`:
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hTLk16 : PflOff.totalLockedMm.toNat = 16 := rfl; have hL96 : LegOff.lockedMm.toNat = 96 := rfl
  have hRb48 : LegOff.rawBasis.toNat = 48 := rfl; have hSd1 : LegOff.side.toNat = 1 := rfl
  have hLbL : lpL.toNat = fLData.toNat + 144 + slotL.toNat * 104 := legPtrAt_toNat hPHiL hLLt
  have hLbS : lpS.toNat = fSData.toNat + 144 + slotS.toNat * 104 := legPtrAt_toNat hPHiS hSLt
  have h16L := u64_add_toNat_noWrap (a := fLData) (b := PflOff.totalLockedMm) (by omega)
  have h96L := u64_add_toNat_noWrap (a := lpL) (b := LegOff.lockedMm) (by omega)
  have h48L := u64_add_toNat_noWrap (a := lpL) (b := LegOff.rawBasis) (by omega)
  have h16S := u64_add_toNat_noWrap (a := fSData) (b := PflOff.totalLockedMm) (by omega)
  have h96S := u64_add_toNat_noWrap (a := lpS) (b := LegOff.lockedMm) (by omega)
  have h48S := u64_add_toNat_noWrap (a := lpS) (b := LegOff.rawBasis) (by omega)
  have hNotM : ∀ (fD : Ptr), UserSecurity.spansDisjoint mData MktOff.size fD PflOff.size →
      ∀ x : UInt64, inSpanNat fD PflOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x := fun fD hd x hx hm => by
    unfold UserSecurity.spansDisjoint at hd; unfold inSpanNat at hx hm; rcases hd with d | d <;> omega
  have hLNotS : ∀ x : UInt64, inSpanNat fLData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x := fun x h1 h2 => by
    have := hL2.p12; unfold UserSecurity.spansDisjoint at this; unfold inSpanNat at h1 h2; rcases this with d | d <;> omega
  have hSNotL : ∀ x : UInt64, inSpanNat fSData PflOff.size.toNat x → ¬ inSpanNat fLData PflOff.size.toNat x := fun x h1 h2 => hLNotS x h2 h1
  obtain ⟨_, e1, he1, kTail⟩ := bind_ok_elim kTail; have hse1 := UserSecurity.storeU64_ok_pure he1
  obtain ⟨_, e2, he2, kTail⟩ := bind_ok_elim kTail; have hse2 := UserSecurity.storeU64_ok_pure he2
  -- Helper peeling `if cond then (storeU8 lp side FLAT; subU64At mData activeLegs 1 >>= jp) else jp ()`:
  have hOptFlat : ∀ (fD sl : UInt64) (cond : Bool) (jp : Unit → SolanaM Unit) (st1 : SvmState),
      fD.toNat + PflOff.size.toNat < 2 ^ 64 → sl.toNat < MAX_LEGS.toNat →
      UserSecurity.spansDisjoint mData MktOff.size fD PflOff.size →
      (if cond = true then do storeU8 (Program.legPtrAt fD sl) LegOff.side SIDE_FLAT; let r ← Program.subU64At mData MktOff.activeLegs 1; jp r else jp ()) st1 = .ok () s' →
      ∃ st2 : SvmState,
        st2.stackSp = st1.stackSp ∧
        (∀ x : UInt64, ¬ inSpanNat (Program.legPtrAt fD sl) PflOff.legStride.toNat x → ¬ inSpanNat mData MktOff.size.toNat x → st2.mem x = st1.mem x) ∧
        st2.readU64 (fD + PflOff.totalLockedMm) = st1.readU64 (fD + PflOff.totalLockedMm) ∧
        st2.readU64 (Program.legPtrAt fD sl + LegOff.lockedMm) = st1.readU64 (Program.legPtrAt fD sl + LegOff.lockedMm) ∧
        jp () st2 = .ok () s' := fun fD sl cond jp st1 hFHi hSl hMD hF => by
    by_cases hc : cond = true
    · replace hF := ite_true_exec hc hF
      obtain ⟨_, q1, hq1, hF⟩ := bind_ok_elim hF; have hsq1 := UserSecurity.storeU8_ok_pure hq1
      obtain ⟨_, st2, hq2, hJp⟩ := bind_ok_elim hF; have hsq2 := (UserSecurity.subU64At_ok_pure hq2).2
      have hLb := legPtrAt_toNat hFHi hSl
      have h1l := u64_add_toNat_noWrap (a := Program.legPtrAt fD sl) (b := LegOff.side) (by omega)
      have h16f := u64_add_toNat_noWrap (a := fD) (b := PflOff.totalLockedMm) (by omega)
      have h96f := u64_add_toNat_noWrap (a := Program.legPtrAt fD sl) (b := LegOff.lockedMm) (by omega)
      have hMNotF : ∀ x : UInt64, ¬ inSpanNat mData MktOff.size.toNat x → st2.mem x = q1.mem x := fun x hnm => by
        rw [hsq2]; exact UserSecurity.mem_writeU64_of_not_inSpan_base hMHi' (off := MktOff.activeLegs) (by decide) hnm
      refine ⟨st2, by rw [hsq2, hsq1]; rfl, fun x hnl hnm => ?_, ?_, ?_, hJp⟩
      · rw [hMNotF x hnm, hsq1]; exact UserSecurity.mem_writeU8_other st1 _ x _ (fun heq => hnl ⟨by rw [heq, h1l]; omega, by rw [heq, h1l]; omega⟩)
      · exact (readU64_eq_of_memEqRange (by rw [h16f]; omega) fun x hx => hMNotF x (hNotM fD hMD x (by unfold inSpan at hx; unfold inSpanNat; rw [h16f] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))).trans
          (by rw [hsq1]; exact readU64_writeU8_disjoint _ _ _ _ (by rw [h16f]; omega) (Or.inr (by omega)))
      · exact (readU64_eq_of_memEqRange (by rw [h96f]; omega) fun x hx => hMNotF x (hNotM fD hMD x (by unfold inSpan at hx; unfold inSpanNat; rw [h96f] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))).trans
          (by rw [hsq1]; exact readU64_writeU8_disjoint _ _ _ _ (by rw [h96f]; omega) (Or.inl (by omega)))
    · replace hF := ite_false_exec hc hF; exact ⟨st1, rfl, fun _ _ _ => rfl, rfl, rfl, hF⟩
  obtain ⟨e3, hSpE3, hME3, hE3TL, hE3LL, kTail⟩ := hOptFlat fLData slotL (rLegL - redL == 0) _ e2 hPHiL hLLt hL2.l1.mp kTail
  obtain ⟨e4, hSpE4, hME4, hE4TS, hE4LS, kTail⟩ := hOptFlat fSData slotS (rLegS - redS == 0) _ e3 hPHiS hSLt hL2.l2.mp kTail
  obtain ⟨_, e5, he5, kTail⟩ := bind_ok_elim kTail
  obtain ⟨_, e6, he6, kTail⟩ := bind_ok_elim kTail
  obtain ⟨_, e7, he7, kTail⟩ := bind_ok_elim kTail
  obtain ⟨_, e8, he8, kTail⟩ := bind_ok_elim kTail
  -- `kTail` has `if rMktL' == 0 && rMktS' == 0 && (← loadU64 totalPosPnl) == 0 then storeU8 deficitMode 0` followed by `log64`:
  have hE9Mem : ∀ x : UInt64, ¬ inSpanNat mData MktOff.size.toNat x → s'.mem x = e8.mem x := by
    by_cases hZ : (rMktL' == 0 && rMktS' == 0) = true
    · simp only [hZ, Bool.true_and] at kTail
      obtain ⟨tp, c1, hc1, kTail⟩ := bind_ok_elim kTail; have _ := (UserSecurity.loadU64_ok_pure hc1).2; subst c1
      by_cases htp : (tp == 0) = true
      · replace kTail := ite_true_exec htp kTail
        obtain ⟨_, e9, he9, kLog⟩ := bind_ok_elim kTail; have hs9 := UserSecurity.storeU8_ok_pure he9
        unfold log64 at kLog; cases kLog
        intro x hnm
        change e9.mem x = e8.mem x
        rw [hs9]; have h5 := u64_add_toNat_noWrap (a := mData) (b := MktOff.deficitMode) (by have : MktOff.deficitMode.toNat = 5 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
        exact UserSecurity.mem_writeU8_other e8 _ x _ (fun heq => hnm ⟨by rw [heq, h5]; omega, by rw [heq, h5]; have : MktOff.deficitMode.toNat = 5 := rfl; have : MktOff.size.toNat = 416 := rfl; omega⟩)
      · replace kTail := ite_false_exec htp kTail; unfold log64 at kTail; cases kTail; intro _ _; rfl
    · simp only [hZ, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at kTail; unfold log64 at kTail; cases kTail; intro _ _; rfl
  have hfLLo : ACC_MEM_LO.toNat ≤ fLData.toNat := hL2.l1.pLo
  have hfLHi : fLData.toNat + PflOff.size.toNat < 2 ^ 64 := hL2.l1.pHi
  have hfSLo : ACC_MEM_LO.toNat ≤ fSData.toNat := hL2.l2.pLo
  have hfSHi : fSData.toNat + PflOff.size.toNat < 2 ^ 64 := hL2.l2.pHi
  have hE4Sp : e4.stackSp = bMid.stackSp := by rw [hSpE4, hSpE3, hse2, hse1]; rfl
  have hBalL5 := syncLegMargins_lock_balance (by omega) hL2.l1.pHi hLLt (by rw [hE4Sp]; omega) (by rw [hE4Sp]; exact hMidHi) he5
  let RHL_L : UInt64 → Prop := fun x => inSpanNat fLData PflOff.headerSize.toNat x ∨ inSpanNat lpL PflOff.legStride.toNat x
  let RHL_S : UInt64 → Prop := fun x => inSpanNat fSData PflOff.headerSize.toNat x ∨ inSpanNat lpS PflOff.legStride.toNat x
  have ⟨_, _, hSp5Le, hSp5D, hM5⟩ := (cfs_syncLegMargins_hl (R := RHL_L) hL2.l1.pHi hLLt (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)).2 e4 () e5 (by rw [hE4Sp]; omega) (by rw [hE4Sp]; exact hMidHi) he5
  have hE5Hi : e5.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp5Le (by rw [hE4Sp]; exact hMidHi)
  have hE5Lo : 64 ≤ e5.stackSp.toNat := by rw [hE4Sp] at hSp5D; omega
  have hBalS6 := syncLegMargins_lock_balance (by omega) hL2.l2.pHi hSLt (by omega) hE5Hi he6
  have ⟨_, _, hSp6Le, hSp6D, hM6⟩ := (cfs_syncLegMargins_hl (R := RHL_S) hL2.l2.pHi hSLt (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)).2 e5 () e6 (by omega) hE5Hi he6
  have hE6Hi : e6.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp6Le hE5Hi
  have hBalL7 := freeLegIfEmpty_lock_balance hL2.l1.pHi hLLt he7
  have ⟨_, _, hSp7Le, _, hM7⟩ := (cfs_freeLegIfEmpty_hl (R := RHL_L) hL2.l1.pHi hLLt (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)).2 e6 () e7 (Nat.zero_le _) hE6Hi he7
  have hE7Hi : e7.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSp7Le hE6Hi
  have hBalS8 := freeLegIfEmpty_lock_balance hL2.l2.pHi hSLt he8
  have ⟨_, _, _, _, hM8⟩ := (cfs_freeLegIfEmpty_hl (R := RHL_S) hL2.l2.pHi hSLt (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)).2 e7 () e8 (Nat.zero_le _) hE7Hi he8
  have hNotRL_of_S : ∀ x, inSpanNat fSData PflOff.size.toNat x → ¬ RHL_L x := fun x hx h =>
    hLNotS x (h.elim (fun hH => ⟨hH.1, by unfold inSpanNat at hH; omega⟩) (fun hLg => ⟨by unfold inSpanNat at hLg; omega, by unfold inSpanNat at hLg; omega⟩)) hx
  have hNotRS_of_L : ∀ x, inSpanNat fLData PflOff.size.toNat x → ¬ RHL_S x := fun x hx h =>
    hSNotL x (h.elim (fun hH => ⟨hH.1, by unfold inSpanNat at hH; omega⟩) (fun hLg => ⟨by unfold inSpanNat at hLg; omega, by unfold inSpanNat at hLg; omega⟩)) hx
  have hLgLIn : ∀ x, inSpanNat lpL PflOff.legStride.toNat x → inSpanNat fLData PflOff.size.toNat x := fun x hLg => by unfold inSpanNat at hLg ⊢; omega
  have hLgSIn : ∀ x, inSpanNat lpS PflOff.legStride.toNat x → inSpanNat fSData PflOff.size.toNat x := fun x hLg => by unfold inSpanNat at hLg ⊢; omega
  -- Connect `e4` to `b1` (for `L`) and `e5` to `b2` (for `S`), and `s'` to `e7` (for `L`) and `e8` (for `S`):
  have hLReadEq : ∀ (st1 st2 : SvmState), (∀ x, inSpanNat fLData PflOff.size.toNat x → st1.mem x = st2.mem x) →
      st1.readU64 (fLData + PflOff.totalLockedMm) = st2.readU64 (fLData + PflOff.totalLockedMm) ∧
      st1.readU64 (lpL + LegOff.lockedMm) = st2.readU64 (lpL + LegOff.lockedMm) := fun st1 st2 hEq =>
    ⟨readU64_eq_of_memEqRange (by rw [h16L]; omega) fun x hx => hEq x (by unfold inSpan at hx; unfold inSpanNat; rw [h16L] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega),
     readU64_eq_of_memEqRange (by rw [h96L]; omega) fun x hx => hEq x (by unfold inSpan at hx; unfold inSpanNat; rw [h96L] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)⟩
  have hSReadEq : ∀ (st1 st2 : SvmState), (∀ x, inSpanNat fSData PflOff.size.toNat x → st1.mem x = st2.mem x) →
      st1.readU64 (fSData + PflOff.totalLockedMm) = st2.readU64 (fSData + PflOff.totalLockedMm) ∧
      st1.readU64 (lpS + LegOff.lockedMm) = st2.readU64 (lpS + LegOff.lockedMm) := fun st1 st2 hEq =>
    ⟨readU64_eq_of_memEqRange (by rw [h16S]; omega) fun x hx => hEq x (by unfold inSpan at hx; unfold inSpanNat; rw [h16S] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega),
     readU64_eq_of_memEqRange (by rw [h96S]; omega) fun x hx => hEq x (by unfold inSpan at hx; unfold inSpanNat; rw [h96S] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)⟩
  have hA1L := hLReadEq a1 s fun x hx => hM1 x (by unfold inSpanNat at hx; omega) id
  have hB1S' := hSReadEq b1 s fun x hx => (hB1S x hx).trans (hM1 x (by unfold inSpanNat at hx; omega) id)
  have hE4_E3_L := hLReadEq e4 e3 fun x hx => hME4 x (fun hLg => hSNotL x (hLgSIn x hLg) hx) (hNotM fLData hL2.l1.mp x hx)
  have hE2_B1_L : e2.readU64 (fLData + PflOff.totalLockedMm) = b1.readU64 (fLData + PflOff.totalLockedMm) ∧
      e2.readU64 (lpL + LegOff.lockedMm) = b1.readU64 (lpL + LegOff.lockedMm) := by
    have hE2E1 := hLReadEq e2 e1 fun x hx => by
      rw [hse2]; exact UserSecurity.mem_writeU64_outside_pure e1 _ x _ (by rw [h48S]; omega) (fun ⟨ha, hb⟩ => hLNotS x hx ⟨by rw [h48S] at ha; omega, by rw [h48S] at hb; omega⟩)
    have hBM := hLReadEq bMid b1 fun x hx => (hMidMem x (by unfold inSpanNat at hx; omega) (hNotM fLData hL2.l1.mp x hx)).trans (hB2L x hx)
    have hE1T : e1.readU64 (fLData + PflOff.totalLockedMm) = bMid.readU64 (fLData + PflOff.totalLockedMm) := by
      rw [hse1]; exact UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h48L]; omega) (by rw [h16L]; omega) (Or.inr (by omega))
    have hE1L : e1.readU64 (lpL + LegOff.lockedMm) = bMid.readU64 (lpL + LegOff.lockedMm) := by
      rw [hse1]; exact UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h48L]; omega) (by rw [h96L]; omega) (Or.inl (by omega))
    exact ⟨hE2E1.1.trans (hE1T.trans hBM.1), hE2E1.2.trans (hE1L.trans hBM.2)⟩
  have hE6_E5_L := hLReadEq e6 e5 fun x hx => hM6 x (by unfold inSpanNat at hx; omega) (hNotRS_of_L x hx)
  have hE9_E7_L := hLReadEq s' e7 fun x hx => (hE9Mem x (hNotM fLData hL2.l1.mp x hx)).trans (hM8 x (by unfold inSpanNat at hx; omega) (hNotRS_of_L x hx))
  have hE5_E4_S := hSReadEq e5 e4 fun x hx => hM5 x (by unfold inSpanNat at hx; omega) (hNotRL_of_S x hx)
  have hE3_B2_S : e3.readU64 (fSData + PflOff.totalLockedMm) = b2.readU64 (fSData + PflOff.totalLockedMm) ∧
      e3.readU64 (lpS + LegOff.lockedMm) = b2.readU64 (lpS + LegOff.lockedMm) := by
    have hE3E2 := hSReadEq e3 e2 fun x hx => hME3 x (fun hLg => hLNotS x (hLgLIn x hLg) hx) (hNotM fSData hL2.l2.mp x hx)
    have hE1BM := hSReadEq e1 bMid fun x hx => by
      rw [hse1]; exact UserSecurity.mem_writeU64_outside_pure bMid _ x _ (by rw [h48L]; omega) (fun ⟨ha, hb⟩ => hSNotL x hx ⟨by rw [h48L] at ha; omega, by rw [h48L] at hb; omega⟩)
    have hBM := hSReadEq bMid b2 fun x hx => hMidMem x (by unfold inSpanNat at hx; omega) (hNotM fSData hL2.l2.mp x hx)
    have hE2T : e2.readU64 (fSData + PflOff.totalLockedMm) = e1.readU64 (fSData + PflOff.totalLockedMm) := by
      rw [hse2]; exact UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h48S]; omega) (by rw [h16S]; omega) (Or.inr (by omega))
    have hE2L : e2.readU64 (lpS + LegOff.lockedMm) = e1.readU64 (lpS + LegOff.lockedMm) := by
      rw [hse2]; exact UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h48S]; omega) (by rw [h96S]; omega) (Or.inl (by omega))
    exact ⟨hE3E2.1.trans (hE2T.trans (hE1BM.1.trans hBM.1)), hE3E2.2.trans (hE2L.trans (hE1BM.2.trans hBM.2))⟩
  have hE7_E6_S := hSReadEq e7 e6 fun x hx => hM7 x (by unfold inSpanNat at hx; omega) (hNotRL_of_S x hx)
  have hE9_E8_S := hSReadEq s' e8 fun x hx => hE9Mem x (hNotM fSData hL2.l2.mp x hx)
  rw [hA1L.1, hA1L.2] at hBalL1; rw [hE4_E3_L.1, hE4_E3_L.2, hE3TL, hE3LL, hE2_B1_L.1, hE2_B1_L.2] at hBalL5
  rw [hE6_E5_L.1, hE6_E5_L.2] at hBalL7
  have hBalL := lock_balance_trans hBalL1 (lock_balance_trans hBalL5 hBalL7)
  rw [← hE9_E7_L.1, ← hE9_E7_L.2] at hBalL
  rw [hB1S'.1, hB1S'.2] at hBalS1; rw [hE5_E4_S.1, hE5_E4_S.2, hE4TS, hE4LS, hE3_B2_S.1, hE3_B2_S.2] at hBalS6
  rw [hE7_E6_S.1, hE7_E6_S.2] at hBalS8
  have hBalS := lock_balance_trans hBalS1 (lock_balance_trans hBalS6 hBalS8)
  rw [← hE9_E8_S.1, ← hE9_E8_S.2] at hBalS
  refine ⟨by rw [← hWdEq, ← hExEq]; exact hGeN, hActLS, hMkLS, hActSS, hMkSS, hBalL, fun j hj hne off hoff => ?_, hBalS, fun j hj hne off hoff => ?_⟩
  · have ⟨hNH, hNL, hInP⟩ := other_leg_not_in_hdr_or_leg hfLHi hLLt hj hne hoff
    have hLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt fLData (UInt64.ofNat j) + UInt64.ofNat off).toNat := by unfold inSpanNat at hInP; omega
    have hNL' : ¬ inSpanNat lpL PflOff.legStride.toNat (Program.legPtrAt fLData (UInt64.ofNat j) + UInt64.ofNat off) := hNL
    have hOut48L : ¬ ((lpL + LegOff.rawBasis).toNat ≤ (Program.legPtrAt fLData (UInt64.ofNat j) + UInt64.ofNat off).toNat ∧
        (Program.legPtrAt fLData (UInt64.ofNat j) + UInt64.ofNat off).toNat < (lpL + LegOff.rawBasis).toNat + 8) := fun ⟨ha, hb⟩ =>
      hNL' ⟨by rw [h48L] at ha; omega, by rw [h48L] at hb; omega⟩
    have hOut48S : ¬ ((lpS + LegOff.rawBasis).toNat ≤ (Program.legPtrAt fLData (UInt64.ofNat j) + UInt64.ofNat off).toNat ∧
        (Program.legPtrAt fLData (UInt64.ofNat j) + UInt64.ofNat off).toNat < (lpS + LegOff.rawBasis).toNat + 8) := fun ⟨ha, hb⟩ =>
      hLNotS _ hInP ⟨by rw [h48S] at ha; omega, by rw [h48S] at hb; omega⟩
    rw [hE9Mem _ (hNotM fLData hL2.l1.mp _ hInP), hM8 _ hLo (hNotRS_of_L _ hInP), hM7 _ hLo (fun h => h.elim hNH hNL),
        hM6 _ hLo (hNotRS_of_L _ hInP), hM5 _ hLo (fun h => h.elim hNH hNL),
        hME4 _ (fun hLg => hSNotL _ (hLgSIn _ hLg) hInP) (hNotM fLData hL2.l1.mp _ hInP),
        hME3 _ hNL (hNotM fLData hL2.l1.mp _ hInP),
        hse2, UserSecurity.mem_writeU64_outside_pure e1 _ _ _ (by rw [h48S]; omega) hOut48S,
        hse1, UserSecurity.mem_writeU64_outside_pure bMid _ _ _ (by rw [h48L]; omega) hOut48L,
        hMidMem _ hLo (hNotM fLData hL2.l1.mp _ hInP), hB2L _ hInP, hOthL1 j hj hne off hoff, hM1 _ hLo id]
  · have ⟨hNH, hNL, hInP⟩ := other_leg_not_in_hdr_or_leg hfSHi hSLt hj hne hoff
    have hLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt fSData (UInt64.ofNat j) + UInt64.ofNat off).toNat := by unfold inSpanNat at hInP; omega
    have hNL' : ¬ inSpanNat lpS PflOff.legStride.toNat (Program.legPtrAt fSData (UInt64.ofNat j) + UInt64.ofNat off) := hNL
    have hOut48S : ¬ ((lpS + LegOff.rawBasis).toNat ≤ (Program.legPtrAt fSData (UInt64.ofNat j) + UInt64.ofNat off).toNat ∧
        (Program.legPtrAt fSData (UInt64.ofNat j) + UInt64.ofNat off).toNat < (lpS + LegOff.rawBasis).toNat + 8) := fun ⟨ha, hb⟩ =>
      hNL' ⟨by rw [h48S] at ha; omega, by rw [h48S] at hb; omega⟩
    have hOut48L : ¬ ((lpL + LegOff.rawBasis).toNat ≤ (Program.legPtrAt fSData (UInt64.ofNat j) + UInt64.ofNat off).toNat ∧
        (Program.legPtrAt fSData (UInt64.ofNat j) + UInt64.ofNat off).toNat < (lpL + LegOff.rawBasis).toNat + 8) := fun ⟨ha, hb⟩ =>
      hSNotL _ hInP ⟨by rw [h48L] at ha; omega, by rw [h48L] at hb; omega⟩
    rw [hE9Mem _ (hNotM fSData hL2.l2.mp _ hInP), hM8 _ hLo (fun h => h.elim hNH hNL), hM7 _ hLo (hNotRL_of_S _ hInP),
        hM6 _ hLo (fun h => h.elim hNH hNL), hM5 _ hLo (hNotRL_of_S _ hInP),
        hME4 _ hNL (hNotM fSData hL2.l2.mp _ hInP),
        hME3 _ (fun hLg => hLNotS _ (hLgLIn _ hLg) hInP) (hNotM fSData hL2.l2.mp _ hInP),
        hse2, UserSecurity.mem_writeU64_outside_pure e1 _ _ _ (by rw [h48S]; omega) hOut48S,
        hse1, UserSecurity.mem_writeU64_outside_pure bMid _ _ _ (by rw [h48L]; omega) hOut48L,
        hMidMem _ hLo (hNotM fSData hL2.l2.mp _ hInP), hOthS1 j hj hne off hoff, hB1S _ hInP, hM1 _ hLo id]

/-- **Compiled Op 17 (`handleClaimResolved`) Bounded Event Lemma**:
    Proves `status = STATUS_RESOLVED`, active leg `slotIdx < 8` on `mkt`, exact pro-rata
    `payout = if resDen = 0 then 0 else (posPnl * resNum) / resDen`, exact `totalCap' = totalCap + payout`,
    and 100% byte-identity of ALL other 7 legs `j ≠ slotIdx`! -/
theorem compiled_op17_bounded_claimResolved {input : Ptr} {s s' : SvmState}
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleClaimResolved input s = .ok () s') :
    ∃ (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx pay : UInt64),
      parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0 ∧
      LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
      pay.toNat = (if (s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedDen)).toNat = 0 then 0
                   else ((s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat *
                         (s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedNum)).toNat) /
                        (s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedDen)).toNat) ∧
      (UserSecurity.ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
       let fData := AccountView.dataPtr pfl
       UserSecurity.pflCap s' fData = UserSecurity.pflCap s fData + pay.toNat ∧
       s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) ∧
       (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
         s'.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
           s.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off))) := by
  have hAccEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  unfold Program.handleClaimResolved at hCall
  obtain ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict3_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h4).1; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h5).1; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have _ := (UserSecurity.checkOwnedMagic_ok_pure h6).1; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h7).1; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have _ := (UserSecurity.requireKeyEq_ok_pure h8).1; subst s8
  obtain ⟨st, s9, h9, k⟩ := bind_ok_elim k; have ⟨hst, _⟩ := UserSecurity.loadU8_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨hStOk, _⟩ := UserSecurity.require_ok_elim h10; subst s10
  have hStRes : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED := by rw [← hst]; exact beq_iff_eq.mp hStOk
  obtain ⟨mid, s11, h11, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure h11).2; subst s11
  obtain ⟨slotIdx, s12, h12, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim h13; subst s13
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have hAct := findLegLoop_active_ne_zero' _ mid slotIdx s h12 hSlLt
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨_, hMkEq⟩ := requireKeyEq_ok h14; subst s14
  obtain ⟨_, s15, h15, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU8_ok_pure h15).2; subst s15
  obtain ⟨_, s16, h16, k⟩ := bind_ok_elim k; have _ := (UserSecurity.loadU64_ok_pure h16).2; subst s16
  obtain ⟨_, s17, h17, k⟩ := bind_ok_elim k; have _ := (UserSecurity.require_ok_elim h17).2; subst s17
  obtain ⟨posPnl, s18, h18, k⟩ := bind_ok_elim k; have ⟨hPP, _⟩ := UserSecurity.loadU64_ok_pure h18; subst s18
  obtain ⟨resNum, s19, h19, k⟩ := bind_ok_elim k; have ⟨hRN, _⟩ := UserSecurity.loadU64_ok_pure h19; subst s19
  obtain ⟨resDen, s20, h20, k⟩ := bind_ok_elim k; have ⟨hRD, _⟩ := UserSecurity.loadU64_ok_pure h20; subst s20
  obtain ⟨pay, a1, ha1, k⟩ := ite_jp_bind_elim k
  have ⟨hPayEq, hSpA1Le, hMA1⟩ : pay.toNat = (if resDen.toNat = 0 then 0 else (posPnl.toNat * resNum.toNat) / resDen.toNat) ∧
      a1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → a1.mem x = s.mem x) := by
    by_cases hZero : (resDen == 0 || posPnl == 0) = true
    · replace ha1 := ite_true_exec hZero ha1; cases ha1
      refine ⟨?_, hSpHi, fun _ _ => rfl⟩
      rcases Bool.or_eq_true _ _ |>.mp hZero with hD0 | hP0
      · have hD : resDen.toNat = 0 := by rw [beq_iff_eq.mp hD0]; rfl
        simp [hD]
      · have hP : posPnl.toNat = 0 := by rw [beq_iff_eq.mp hP0]; rfl
        split <;> simp [hP]
    · replace ha1 := ite_false_exec hZero ha1
      have hDNe : resDen.toNat ≠ 0 := fun h => hZero (by
        have : resDen = 0 := UserSecurity.u64_eq_of_toNat h; simp [this])
      have ⟨_, hDiv, _, _⟩ := LeanSVM.Math.mulDiv64_ok_spec posPnl resNum resDen pay s a1 (by omega) ha1
      have ⟨_, _, hLe, _, hM⟩ := (cfs_mulDiv64 (R := fun _ => False) posPnl resNum resDen).2 s pay a1 (by omega) hSpHi ha1
      exact ⟨by simp [hDNe, hDiv], Nat.le_trans hLe hSpHi, fun x hx => hM x hx id⟩
  rw [hPP, hRN, hRD] at hPayEq
  refine ⟨dex, mkt, pfl, ix, progId, slotIdx, pay, h0, hStRes, hSlLt, hAct, hMkEq.symm, hPayEq, fun hL => ?_⟩
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  have hdEq : dData.toNat = (AccountView.dataPtr dex).toNat := rfl
  have hmEq : mData.toNat = (AccountView.dataPtr mkt).toNat := rfl
  have hfEq : fData.toNat = (AccountView.dataPtr pfl).toNat := rfl
  have hPLo' : ACC_MEM_LO.toNat ≤ fData.toNat := by have := hL.pLo; change UserSecurity.ACC_MEM_LO.toNat ≤ fData.toNat at this; omega
  have hPHi' : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hL.pHi
  have hLb : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hPHi' hSlLt
  have hM : MAX_LEGS.toNat = 8 := rfl; have hZ : PflOff.size.toNat = 976 := rfl
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hTLk16 : PflOff.totalLockedMm.toNat = 16 := rfl; have hCap88 : PflOff.capital.toNat = 88 := rfl
  have hPP64 : LegOff.posPnl.toNat = 64 := rfl
  have h16 := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by omega)
  have h88 := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by omega)
  have h64 := u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega)
  have hPflNotDM : ∀ x : UInt64, inSpanNat fData PflOff.size.toNat x →
      ¬ inSpanNat dData DexOff.size.toNat x ∧ ¬ inSpanNat mData MktOff.size.toNat x := fun x hx =>
    ⟨fun hD => by have := hL.dp; unfold UserSecurity.spansDisjoint at this; unfold inSpanNat at hx hD; rcases this with d | d <;> omega,
     fun hMk => by have := hL.mp; unfold UserSecurity.spansDisjoint at this; unfold inSpanNat at hx hMk; rcases this with d | d <;> omega⟩
  have hA1Cap : a1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
    readU64_eq_of_memEqRange (by rw [h88]; omega) fun x hx => hMA1 x (by unfold inSpan at hx; rw [h88] at hx; omega)
  have hA1TLk : a1.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (by rw [h16]; omega) fun x hx => hMA1 x (by unfold inSpan at hx; rw [h16] at hx; omega)
  have hAfterPay : ∃ a2 : SvmState,
      UserSecurity.pflCap a2 fData = UserSecurity.pflCap s fData + pay.toNat ∧
      a2.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → ∀ off : Nat, off < PflOff.legStride.toNat →
        a2.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off) =
          s.mem (Program.legPtrAt fData (UInt64.ofNat j) + UInt64.ofNat off)) ∧
      a2.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (do
        if posPnl > 0 then Program.subU64At mData MktOff.totalPosPnl posPnl
        storeU64 lp LegOff.posPnl 0
        Program.freeLegIfEmpty fData slotIdx
        Program.sweepResolvedDust dData mData) a2 = .ok () s' := by
    by_cases hPayP : pay > 0
    · replace k := ite_true_exec hPayP k
      obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; have hsb1 := (UserSecurity.subU64At_ok_pure hb1).2
      obtain ⟨_, b2, hb2, k⟩ := bind_ok_elim k; have hsb2 := (UserSecurity.subU64At_ok_pure hb2).2
      obtain ⟨_, b3, hb3, k⟩ := bind_ok_elim k; have ⟨hNW, hsb3⟩ := UserSecurity.addU64At_ok_pure hb3
      obtain ⟨_, a2, hb4, k⟩ := bind_ok_elim k; have hsb4 := (UserSecurity.addU64At_ok_pure hb4).2
      have hB2Pfl : ∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → b2.mem x = a1.mem x := fun x hx => by
        rw [hsb2, UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.totalResidual) (by decide) (hPflNotDM x hx).1,
            hsb1, UserSecurity.mem_writeU64_of_not_inSpan_base hL.mHi (off := MktOff.realizedPool) (by decide) (hPflNotDM x hx).2]
      have hA2B3 : ∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → a2.mem x = b3.mem x := fun x hx => by
        rw [hsb4]; exact UserSecurity.mem_writeU64_of_not_inSpan_base hL.dHi (off := DexOff.totalCapital) (by decide) (hPflNotDM x hx).1
      have hB2Cap : b2.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
        (readU64_eq_of_memEqRange (by rw [h88]; omega) fun x hx => hB2Pfl x (by unfold inSpan at hx; unfold inSpanNat; rw [h88] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)).trans hA1Cap
      have hB2TLk : b2.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
        (readU64_eq_of_memEqRange (by rw [h16]; omega) fun x hx => hB2Pfl x (by unfold inSpan at hx; unfold inSpanNat; rw [h16] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)).trans hA1TLk
      have hCapEq : (a2.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + pay.toNat := by
        rw [readU64_eq_of_memEqRange (by rw [h88]; omega) (fun x hx => hA2B3 x (by unfold inSpan at hx; unfold inSpanNat; rw [h88] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)),
            hsb3, UserSecurity.readU64_writeU64_same_pure, u64_add_toNat_noWrap hNW, hB2Cap]
      have hTLkEq : a2.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
        have h88' : (AccountView.dataPtr pfl + PflOff.capital).toNat = (AccountView.dataPtr pfl).toNat + 88 := h88
        have h16' : (AccountView.dataPtr pfl + PflOff.totalLockedMm).toNat = (AccountView.dataPtr pfl).toNat + 16 := h16
        rw [readU64_eq_of_memEqRange (by rw [h16]; omega) (fun x hx => hA2B3 x (by unfold inSpan at hx; unfold inSpanNat; rw [h16] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)),
            hsb3, UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by rw [h88']; omega) (by rw [h16']; omega) (Or.inr (by omega)), hB2TLk]
      refine ⟨a2, by unfold UserSecurity.pflCap; rw [hCapEq, hTLkEq]; omega, hTLkEq, fun j hj hne off hoff => ?_, by rw [hsb4, hsb3, hsb2, hsb1]; exact hSpA1Le, k⟩
      have ⟨hNH, _, hInP⟩ := other_leg_not_in_hdr_or_leg hPHi' hSlLt hj hne hoff
      rw [hA2B3 _ hInP, hsb3, UserSecurity.mem_writeU64_outside_pure b2 _ _ _ (by rw [h88]; omega) (fun ⟨ha, hb⟩ => hNH ⟨by rw [h88] at ha; omega, by rw [h88] at hb; omega⟩),
          hB2Pfl _ hInP, hMA1 _ (by unfold inSpanNat at hInP; omega)]
    · replace k := ite_false_exec hPayP k
      have hPay0 : pay.toNat = 0 := by have : ¬ (0 < pay.toNat) := fun h => hPayP (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨a1, by unfold UserSecurity.pflCap; rw [hA1Cap, hA1TLk, hPay0]; omega, hA1TLk,
        fun j hj hne off hoff => hMA1 _ (by have := (other_leg_not_in_hdr_or_leg hPHi' hSlLt hj hne hoff).2.2; unfold inSpanNat at this; omega), hSpA1Le, k⟩
  obtain ⟨a2, hA2Cap, hA2TLk, hA2Oth, hA2Hi, k⟩ := hAfterPay
  have hAfterPP : ∃ a3 : SvmState, a3.stackSp = a2.stackSp ∧
      (∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → a3.mem x = a2.mem x) ∧
      (do storeU64 lp LegOff.posPnl 0; Program.freeLegIfEmpty fData slotIdx; Program.sweepResolvedDust dData mData) a3 = .ok () s' := by
    by_cases hPPp : posPnl > 0
    · replace k := ite_true_exec hPPp k
      obtain ⟨_, a3, ha3, k⟩ := bind_ok_elim k; have hs3 := (UserSecurity.subU64At_ok_pure ha3).2
      exact ⟨a3, by rw [hs3]; rfl, fun x hx => by rw [hs3]; exact UserSecurity.mem_writeU64_of_not_inSpan_base hL.mHi (off := MktOff.totalPosPnl) (by decide) (hPflNotDM x hx).2, k⟩
    · replace k := ite_false_exec hPPp k; exact ⟨a2, rfl, fun _ _ => rfl, k⟩
  obtain ⟨a3, hA3Sp, hA3Pfl, k⟩ := hAfterPP
  obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have hsa4 := UserSecurity.storeU64_ok_pure ha4
  obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k
  -- `ha5`: `freeLegIfEmpty fData slotIdx` only touches `fData.legCount` (4..5) and `lp` (`[lp..lp+104)`), NEVER `capital`(88), `totalLockedMm`(16), or other legs!
  -- `k`: `sweepResolvedDust dData mData` only touches `dData`/`mData`, NEVER `fData`!
  let RFree : UInt64 → Prop := fun x => inSpanNat (fData + PflOff.legCount) 1 x ∨ inSpanNat lp PflOff.legStride.toNat x
  have hFreePfl : ∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → ¬ RFree x → a5.mem x = a4.mem x := fun x _ hNR => by
    unfold Program.freeLegIfEmpty at ha5
    obtain ⟨act, q1, hq1, kq⟩ := bind_ok_elim ha5; have _ := (UserSecurity.loadU8_ok_pure hq1).2; subst q1
    by_cases hA : (act != 0) = true
    · replace kq := ite_true_exec hA kq
      obtain ⟨sd, q2, hq2, kq⟩ := bind_ok_elim kq; have _ := (UserSecurity.loadU8_ok_pure hq2).2; subst q2
      obtain ⟨rb, q3, hq3, kq⟩ := bind_ok_elim kq; have _ := (UserSecurity.loadU64_ok_pure hq3).2; subst q3
      obtain ⟨pn, q4, hq4, kq⟩ := bind_ok_elim kq; have _ := (UserSecurity.loadU64_ok_pure hq4).2; subst q4
      obtain ⟨lk, q5, hq5, kq⟩ := bind_ok_elim kq; have _ := (UserSecurity.loadU64_ok_pure hq5).2; subst q5
      by_cases hFl : (sd == SIDE_FLAT && rb == 0 && pn == 0 && lk == 0) = true
      · replace kq := ite_true_exec hFl kq
        obtain ⟨_, q6, hq6, kq⟩ := bind_ok_elim kq
        obtain ⟨_, q7, hq7, kq⟩ := bind_ok_elim kq; have _ := (UserSecurity.loadU8_ok_pure hq7).2; subst q7
        have hsq8 := UserSecurity.storeU8_ok_pure kq
        have hW : (PflOff.legStride >>> 3).toNat = 13 := by decide
        have h0n : (0 : UInt64).toNat = 0 := rfl
        have hLpEq : (Program.legPtrAt fData slotIdx).toNat = lp.toNat := rfl
        have hZOk := UserSecurity.zeroWordsLoop_ok_pure (by rw [hW, h0n]; omega) hq6
        have h4 := u64_add_toNat_noWrap (a := fData) (b := PflOff.legCount) (by have : PflOff.legCount.toNat = 4 := rfl; have := hL.pHi; omega)
        rw [hsq8, UserSecurity.mem_writeU8_other q6 _ x _ (fun heq => hNR (Or.inl ⟨by rw [heq, h4]; omega, by rw [heq, h4]; have : PflOff.legCount.toNat = 4 := rfl; omega⟩)),
            hZOk.2.2.2.1 x (fun ⟨ha, hb⟩ => hNR (Or.inr ⟨by rw [h0n] at ha; exact ha, by rw [h0n, hW] at hb; omega⟩))]
      · replace kq := ite_false_exec hFl kq; cases kq; rfl
    · replace kq := ite_false_exec hA kq; cases kq; rfl
  have hSpA4 : a4.stackSp = a2.stackSp := by rw [hsa4]; exact hA3Sp
  have hSpA5Le : a5.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have ⟨_, _, hLe, _, _⟩ := (cfs_freeLegIfEmpty_hl (R := fun _ => True) hPHi' hSlLt (fun _ _ => trivial) (fun _ _ => trivial)).2 a4 () a5 (Nat.zero_le _) (by rw [hSpA4]; exact hA2Hi) ha5
    exact Nat.le_trans hLe (by rw [hSpA4]; exact hA2Hi)
  have ⟨_, _, _, _, hMSweep⟩ := (cfs_sweepResolvedDust_in (R := fun x => inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x)
    (Nat.le_of_lt hL.dHi) (Nat.le_of_lt hL.mHi) (fun _ hx => Or.inl hx) (fun _ hx => Or.inr hx)).2 a5 () s' (Nat.zero_le _) hSpA5Le k
  have hS'A5 : ∀ x : UInt64, inSpanNat fData PflOff.size.toNat x → s'.mem x = a5.mem x := fun x hx =>
    hMSweep x (by unfold inSpanNat at hx; omega) (fun h => h.elim (hPflNotDM x hx).1 (hPflNotDM x hx).2)
  have h4 := u64_add_toNat_noWrap (a := fData) (b := PflOff.legCount) (by have : PflOff.legCount.toNat = 4 := rfl; omega)
  have hCapFinal : s'.readU64 (fData + PflOff.capital) = a2.readU64 (fData + PflOff.capital) :=
    readU64_eq_of_memEqRange (by rw [h88]; omega) fun x hx => by
      unfold inSpan at hx; rw [h88] at hx; have : (8 : UInt64).toNat = 8 := rfl
      have hInP : inSpanNat fData PflOff.size.toNat x := ⟨by omega, by omega⟩
      rw [hS'A5 x hInP, hFreePfl x hInP (fun h => h.elim (fun hc => by unfold inSpanNat at hc; rw [h4] at hc; have : PflOff.legCount.toNat = 4 := rfl; omega) (fun hl => by unfold inSpanNat at hl; omega)),
          hsa4, UserSecurity.mem_writeU64_outside_pure a3 _ x _ (by rw [h64]; omega) (fun ⟨ha, _⟩ => by rw [h64] at ha; omega), hA3Pfl x hInP]
  have hTLkFinal : s'.readU64 (fData + PflOff.totalLockedMm) = a2.readU64 (fData + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (by rw [h16]; omega) fun x hx => by
      unfold inSpan at hx; rw [h16] at hx; have : (8 : UInt64).toNat = 8 := rfl
      have hInP : inSpanNat fData PflOff.size.toNat x := ⟨by omega, by omega⟩
      rw [hS'A5 x hInP, hFreePfl x hInP (fun h => h.elim (fun hc => by unfold inSpanNat at hc; rw [h4] at hc; have : PflOff.legCount.toNat = 4 := rfl; omega) (fun hl => by unfold inSpanNat at hl; omega)),
          hsa4, UserSecurity.mem_writeU64_outside_pure a3 _ x _ (by rw [h64]; omega) (fun ⟨ha, _⟩ => by rw [h64] at ha; omega), hA3Pfl x hInP]
  refine ⟨by unfold UserSecurity.pflCap; rw [hCapFinal, hTLkFinal]; exact hA2Cap, hTLkFinal.trans hA2TLk, fun j hj hne off hoff => ?_⟩
  have ⟨hNH, hNL, hInP⟩ := other_leg_not_in_hdr_or_leg hPHi' hSlLt hj hne hoff
  rw [hS'A5 _ hInP, hFreePfl _ hInP (fun h => h.elim (fun hc => hNH ⟨by unfold inSpanNat at hc; rw [h4] at hc; have : PflOff.legCount.toNat = 4 := rfl; omega, by unfold inSpanNat at hc; rw [h4] at hc; have : PflOff.legCount.toNat = 4 := rfl; omega⟩) hNL),
      hsa4, UserSecurity.mem_writeU64_outside_pure a3 _ _ _ (by rw [h64]; omega) (fun ⟨ha, hb⟩ => hNL ⟨by dsimp only [lp] at h64 hLb ⊢; rw [h64] at ha; omega, by dsimp only [lp] at h64 hLb ⊢; rw [h64] at hb; omega⟩),
      hA3Pfl _ hInP, hA2Oth j hj hne off hoff]

/-- **Compiled Op 23 (`handleTradeWithMatcher`) Authorization + Limit + Spread Bounds**:
    Pairs `UserLedger.compiled_op23_active_user_matcher_trade` directly with
    `T3.validateMatcherLeg_enforces_limit` (every fill obeys `0 < fillQty ≤ maxQty` and directional
    `limitPrice`) and `T3.applyExecSpread_exact_clamp_and_zero_sum` (clamped spread `|execP - markP| ≤ maxSlip`
    with exact zero-sum capital conservation between Long and Short)! -/
theorem compiled_op23_matcher_leg_and_spread_bounds {percProg : Pubkey} {input : Ptr} {s s' : SvmState}
    (hPol : CpiPolicy percProg s.cpiHandler)
    (hSpLo : 32768 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleTradeWithMatcher input s = .ok () s') :
    (∃ (n k : UInt64) (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkts : List AccountView),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok takerPfl s ∧
      AccountView.nextCursor takerPfl s = .ok takerOwner s ∧
      AccountView.nextCursor takerOwner s = .ok lpPfl s ∧
      AccountView.nextCursor lpPfl s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok matcherCtx s ∧
      s.readU8 (takerOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      UserSecurity.readPubkey s (AccountView.keyPtr takerOwner) =
        UserSecurity.readPubkey s (AccountView.dataPtr takerPfl + PflOff.owner) ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ≠ Pubkey.zero ∧
      UserSecurity.readPubkey s (AccountView.keyPtr matcherCtx) =
        UserSecurity.readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ∧
      1 ≤ k.toNat ∧ k.toNat ≤ MAX_LEGS.toNat ∧ mkts.length = k.toNat) ∧
    (∀ (legRetPtr maxQty limitPrice execPrice fillQty : UInt64) (takerIsBuying : UInt8) (st st' : SvmState),
      Program.validateMatcherLeg legRetPtr maxQty limitPrice takerIsBuying st = .ok (execPrice, fillQty) st' →
      0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
      0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
      (limitPrice ≠ 0 →
        (takerIsBuying ≠ 0 → execPrice.toNat ≤ limitPrice.toNat) ∧
        (takerIsBuying = 0 → limitPrice.toNat ≤ execPrice.toNat))) ∧
    (∀ (mData fLData fSData qty execPrice : UInt64) (st st' : SvmState),
      64 ≤ st.stackSp.toNat → st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      STACK_MEM_HI.toNat ≤ fLData.toNat → STACK_MEM_HI.toNat ≤ fSData.toNat →
      fLData.toNat + PflOff.size.toNat < 2 ^ 64 → fSData.toNat + PflOff.size.toNat < 2 ^ 64 →
      spansDisjoint fLData PflOff.size fSData PflOff.size →
      Program.applyExecSpread mData fLData fSData qty execPrice true st = .ok () st' →
      (let markP := st.readU64 (mData + MktOff.markPrice)
       let maxMove := st.readU64 (mData + MktOff.maxMoveBps)
       let diff := if execPrice > markP then execPrice - markP else markP - execPrice
       (execPrice ≠ 0 → execPrice ≠ markP →
         diff.toNat ≤ (markP.toNat * maxMove.toNat) / BPS_DEN.toNat) ∧
       (st'.readU64 (fLData + PflOff.capital)).toNat + (st'.readU64 (fSData + PflOff.capital)).toNat =
         (st.readU64 (fLData + PflOff.capital)).toNat + (st.readU64 (fSData + PflOff.capital)).toNat)) :=
  ⟨UserLedger.compiled_op23_active_user_matcher_trade hPol hSpLo hSpHi hCall,
   fun _ _ _ _ _ _ _ _ h => (T3.validateMatcherLeg_enforces_limit h).2,
   fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h =>
     T3.applyExecSpread_exact_clamp_and_zero_sum h1 h2 h3 h4 h5 h6 h7 h⟩

/-! ===========================================================================
    SECTION 4: CHAIN COMMIT BRIDGES & SINGLE-STEP BOUNDED ATTRIBUTION
    (ALL 24 COMPILED OPCODES + ARBITRARY EXTERNAL OP 23 MATCHERS)
    =========================================================================== -/

private abbrev SlotND (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (j : Nat) (hj : j < metas.length) : Prop :=
  ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false

private abbrev SlotHdr (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (j : Nat) : Prop :=
  (∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x →
    sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
  (∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x →
    sPost.mem x = (serializeTx c metas signers ix progId).mem x)

private abbrev SlotFullUnch (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (j : Nat) (hj : j < metas.length) : Prop :=
  SlotHdr c metas signers ix progId sPost j ∧
  (∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
    (c.acctOrEmpty (metas[j]'hj).key).data.size x →
    sPost.mem x = (serializeTx c metas signers ix progId).mem x)

private abbrev AcctDataUnch (c c' : Chain) (k : Pubkey) : Prop :=
  ∀ old : ChainAcct, c.accts k = some old → ∃ a' : ChainAcct, c'.accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data

private theorem activePfl_not_closed {df : DeploymentFacts} {u pKey : Pubkey} {c : Chain}
    (hAct : ChainActivePflOk df u pKey c) (hCl : ChainClosedPflOk df pKey c) : False := by
  obtain ⟨a1, h1, _, _, hM1, _⟩ := hAct; obtain ⟨a2, h2, _, _, hM2, _⟩ := hCl
  rw [h1] at h2; cases h2; rw [hM1] at hM2; exact absurd hM2 (by decide)

private theorem pfl_sz_own {df : DeploymentFacts} {u pKey : Pubkey} {c : Chain}
    (hAct : ChainActivePflOk df u pKey c) {old : ChainAcct} (hOld : c.accts pKey = some old) :
    old.data.size = PflOff.size.toNat ∧ old.owner = df.percProgId ∧
    byteArrayReadU32 old.data PflOff.magic.toNat = MAGIC_PORTFOLIO := by
  obtain ⟨a, hA, hO, hS, hM, _⟩ := hAct; rw [hA] at hOld; cases hOld; exact ⟨hS, hO, hM⟩

private theorem hdr_not_data (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j k : Nat} (hj : j < metas.length) (hk : k < metas.length)
    (hndJ : SlotND c metas signers j hj) (hndK : SlotND c metas signers k hk) {x : UInt64}
    (hxHdr : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
             inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x)
    (len : UInt64) (hfit : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) len x := by
  have h := slot_hdr_not_in_field_span c metas signers ix progId hB hj hk hndJ hndK hxHdr 0 len (by have : (0 : UInt64).toNat = 0 := rfl; omega)
  rwa [u64_add_0] at h

private theorem data_not_other_data (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k)
    (hndJ : SlotND c metas signers j hj) (hndK : SlotND c metas signers k hk) {x : UInt64}
    (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x)
    (len : UInt64) (hfit : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) len x := by
  have h := slot_data_not_in_other_field_span c metas signers ix progId hB hj hk hne hndJ hndK hx 0 len (by have : (0 : UInt64).toNat = 0 := rfl; omega)
  rwa [u64_add_0] at h

private theorem acctUnch_of_not_mut (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) {Mut : Nat → Prop}
    (hUnch : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → ¬ Mut j → SlotFullUnch c metas signers ix progId sPost j hj) (k : Pubkey)
    (hNotMut : ∀ old, c.accts k = some old → ∀ j (hj : j < metas.length), (metas[j]'hj).key = k → SlotND c metas signers j hj → ¬ Mut j) :
    AcctDataUnch c (commitTx c metas signers sPost) k := fun old hOld => by
  obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix progId sPost k old hB hOld fun j hj hkj hnd => by
    have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have ⟨⟨a1, a2⟩, a3⟩ := hUnch j hj hnd (hNotMut old hOld j hj hkj hnd)
    exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
  exact ⟨a', hA', hO, hD⟩

private theorem slot_magic_read (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : SlotND c metas signers j hj)
    {a : ChainAcct} (hOr : c.acctOrEmpty (metas[j]'hj).key = a) (hSz : 4 ≤ a.data.size) :
    (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
      byteArrayReadU32 a.data 0 := by
  have h := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd 0 (by rw [hOr]; exact hSz)
  rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h; exact h

private theorem signer_of_pflOwner_slot (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    {jp jo : Nat} (hjp : jp < metas.length) (hjo : jo < metas.length) (hndP : SlotND c metas signers jp hjp) (hndO : SlotND c metas signers jo hjo)
    (hkj : (metas[jp]'hjp).key = pKey)
    (hSig : (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo + ABI.accIsSignerOffset) ≠ 0)
    (hKeyEq : UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo)) =
      UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.owner)) :
    u ∈ signers := by
  obtain ⟨pA, hPEq, _, hPSz, _, _, hPOwner⟩ := hAct
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have hIo := slotInfo c metas signers ix df.percProgId hB hjo hndO
  have hO56 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.owner.toNat (by rw [hOr, hPSz]; decide)
  rw [hOr] at hO56
  have hEqU : (metas[jo]'hjo).key = u := by rw [← hIo.2.2.2.1, readPubkey_eq_of_user hKeyEq]; simpa [UInt64.ofNat_toNat] using hO56.trans hPOwner
  exact hEqU ▸ hIo.2.2.2.2.2.2.2.1.mp hSig

private theorem foreign_pfl_ne_pKey (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    {jd jp : Nat} (hjd : jd < metas.length) (hjp : jp < metas.length) (hndD : SlotND c metas signers jd hjd) (hndP : SlotND c metas signers jp hjp)
    (hDexNe : (metas[jd]'hjd).key ≠ df.dexKey)
    (hPflDex : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.dex) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))) :
    (metas[jp]'hjp).key ≠ pKey := fun hEq => by
  obtain ⟨pA, hPEq, _, hPSz, _, hPDex, _⟩ := hAct
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hEq, hPEq]
  have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
  have hD24 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.dex.toNat (by rw [hOr, hPSz]; decide)
  rw [hOr, show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl] at hD24
  exact hDexNe (hId.2.2.2.1.symm.trans (hPflDex.symm.trans (hD24.trans hPDex)))

private theorem dex_eq_of_pfl_eq_pKey (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    {jd jp : Nat} (hjd : jd < metas.length) (hjp : jp < metas.length) (hndD : SlotND c metas signers jd hjd) (hndP : SlotND c metas signers jp hjp)
    (hHit : (metas[jp]'hjp).key = pKey)
    (hPflDex : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.dex) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))) :
    (metas[jd]'hjd).key = df.dexKey :=
  Classical.byContradiction fun hne => foreign_pfl_ne_pKey df c metas signers ix hB hAct hjd hjp hndD hndP hne hPflDex hHit

private theorem vaultMeta_slot_info (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix) (hV0 : ChainVaultMetaOk df c) {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length)
    (hndD : SlotND c metas signers jd hjd) (hndV : SlotND c metas signers jv hjv) (hDexEq : (metas[jd]'hjd).key = df.dexKey)
    (hVpLink : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda)) :
    let sPre := serializeTx c metas signers ix df.percProgId
    let pV := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv
    (metas[jv]'hjv).key = df.vaultTokKey ∧ (c.acctOrEmpty (metas[jv]'hjv).key).data.size = 165 ∧
    sPre.readU32 (AccountView.dataPtr pV + 109) = 0 ∧
    LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr pV + 32) = df.vaultPdaKey ∧
    sPre.readU32 (AccountView.dataPtr pV + 72) = 0 := by
  dsimp only
  obtain ⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, _, hDVp, hVInit, hVOwn, hVDel, hVNat⟩ := hV0
  have hIv := slotInfo c metas signers ix df.percProgId hB hjv hndV
  have hOrD : c.acctOrEmpty (metas[jd]'hjd).key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq, hDAcc]
  have hVpD := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjd hndD DexOff.vaultPda.toNat (by rw [hOrD, hDSz0]; decide)
  rw [hOrD, show UInt64.ofNat DexOff.vaultPda.toNat = DexOff.vaultPda from rfl] at hVpD
  have hVpKey : (metas[jv]'hjv).key = df.vaultTokKey := by rw [← hIv.2.2.2.1, hVpLink, hVpD]; exact hDVp
  have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hVpKey, hVAcc]
  have hVSz : (c.acctOrEmpty (metas[jv]'hjv).key).data.size = 165 := by rw [hOrV]; exact hVInit.2.1
  have hNat := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 109 (by rw [hVSz]; decide)
  have hOwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjv hndV 32 (by rw [hVSz]; decide)
  have hDel := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 72 (by rw [hVSz]; decide)
  rw [hOrV, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat
  rw [hOrV, show UInt64.ofNat 32 = (32 : UInt64) from rfl] at hOwn
  rw [hOrV, show UInt64.ofNat 72 = (72 : UInt64) from rfl] at hDel
  exact ⟨hVpKey, hVSz, hNat.trans hVNat, hOwn.trans hVOwn, hDel.trans hVDel⟩

private theorem noop_of_acctDataUnch {df : DeploymentFacts} {u pKey : Pubkey} {signers : List Pubkey} {c c' : Chain}
    (hAct : ChainActivePflOk df u pKey c) (hU : AcctDataUnch c c' pKey) :
    BoundedEventValid df u pKey signers c c' .noop ∧ ¬ ChainClosedPflOk df pKey c' := by
  obtain ⟨pA, hPEq, hPOwn, hPSz, hPMag, hPDex, hPOwner⟩ := hAct
  obtain ⟨pA', hPEq', hPOwn', hPD'⟩ := hU pA hPEq
  have hAct' : ChainActivePflOk df u pKey c' :=
    ⟨pA', hPEq', hPOwn'.trans hPOwn, by rw [hPD']; exact hPSz, by rw [hPD']; exact hPMag,
      by rw [hPD']; exact hPDex, by rw [hPD']; exact hPOwner⟩
  exact ⟨Or.inl (by unfold Chain.acctOrEmpty; rw [hPEq, hPEq']; exact hPD'), activePfl_not_closed hAct'⟩

private theorem noop_of_ro {df : DeploymentFacts} {u pKey : Pubkey} {signers : List Pubkey} {c c' : Chain}
    (hAct : ChainActivePflOk df u pKey c) (hRO : c'.accts pKey = c.accts pKey) :
    BoundedEventValid df u pKey signers c c' .noop ∧ ¬ ChainClosedPflOk df pKey c' := by
  obtain ⟨pA, hPEq, hPOwn, hPSz, hPMag, hPDex, hPOwner⟩ := hAct
  have hAct' : ChainActivePflOk df u pKey c' := ⟨pA, hRO.trans hPEq, hPOwn, hPSz, hPMag, hPDex, hPOwner⟩
  exact ⟨Or.inl (by unfold Chain.acctOrEmpty; rw [hRO]), activePfl_not_closed hAct'⟩

private theorem not_closed_of_slot_magic (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hAct : ChainActivePflOk df u pKey c) {jp : Nat} (hjp : jp < metas.length) (hkj : (metas[jp]'hjp).key = pKey)
    (hndP : SlotND c metas signers jp hjp) (hHdr : SlotHdr c metas signers ix df.percProgId sPost jp)
    (hMagEq : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.magic) =
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.magic)) :
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  obtain ⟨pA, hPEq, hPOwn, hPSz, hPMag, _, _⟩ := hAct
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  rcases commitTx_accts_cases c metas signers sPost pKey with hRO | ⟨j', hj', hkj', hWrt', hnd', _⟩
  · intro ⟨a2, h2, _, _, hM2, _⟩; rw [hRO, hPEq] at h2; cases h2; rw [hPMag] at hM2; exact absurd hM2 (by decide)
  · have hjj : j' = jp := if h : j' = jp then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hjp h hnd' hndP)
    subst j'
    obtain ⟨pA', hPA', _, _, _, _, _, hR32, _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPEq jp hjp hkj hndP hWrt' hHdr.1 hHdr.2
    have hPreM := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjp hndP 0 (by rw [hOr, hPSz]; decide)
    rw [hOr] at hPreM
    intro ⟨a2, h2, _, _, hM2, _⟩; rw [hPA'] at h2; cases h2
    rw [show PflOff.magic.toNat = 0 from rfl, hR32 0 (by rw [hPSz]; decide)] at hM2
    have hM := hMagEq; rw [show PflOff.magic = (0 : UInt64) from rfl, u64_add_0] at hM
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hPreM hM2
    rw [hM, hPreM, show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hM2; exact absurd hM2 (by decide)

private theorem commitTx_pfl_allLegs_eq_of_mem (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hAct : ChainActivePflOk df u pKey c) {jp : Nat} (hjp : jp < metas.length) (hkj : (metas[jp]'hjp).key = pKey)
    (hndP : SlotND c metas signers jp hjp) (hHdr : SlotHdr c metas signers ix df.percProgId sPost jp)
    (hMem : ∀ i : Nat, PflOff.headerSize.toNat ≤ i → i < PflOff.size.toNat →
      sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + UInt64.ofNat i) =
      (serializeTx c metas signers ix df.percProgId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + UInt64.ofNat i)) :
    chainPflAllLegsBytesEq c (commitTx c metas signers sPost) pKey := by
  obtain ⟨pA, hPEq, _, hPSz, _, _, _⟩ := hAct
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have hIp := slotInfo c metas signers ix df.percProgId hB hjp hndP
  rcases commitTx_accts_cases c metas signers sPost pKey with hRO | ⟨j', hj', hkj', hWrt', hnd', _⟩
  · exact chainPflAllLegsBytesEq_of_data_eq (by unfold Chain.acctOrEmpty; rw [hRO])
  · have hjj : j' = jp := if h : j' = jp then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hjp h hnd' hndP)
    subst j'
    obtain ⟨pA', hPA', _, _, _, hRB, _, _, _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPEq jp hjp hkj hndP hWrt' hHdr.1 hHdr.2
    intro j hj off hoff
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h8 : MAX_LEGS.toNat = 8 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
    let idx := PflOff.headerSize.toNat + j * PflOff.legStride.toNat + off
    have hLt : idx < pA.data.size := by rw [hPSz]; dsimp only [idx]; rw [h144, h104]; omega
    unfold Chain.acctOrEmpty; rw [hPA', hPEq, hRB idx hLt, hMem idx (by dsimp only [idx]; omega) (by rw [← hPSz]; exact hLt),
      hIp.2.2.2.2.2.2.2.2 idx (by rw [hOr]; exact hLt), hOr]

private theorem commitTx_pfl_otherLegs_eq_of_mem (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hAct : ChainActivePflOk df u pKey c) {jp : Nat} (hjp : jp < metas.length) (hkj : (metas[jp]'hjp).key = pKey)
    (hndP : SlotND c metas signers jp hjp) (hHdr : SlotHdr c metas signers ix df.percProgId sPost jp)
    {slotIdx : Nat}
    (hMem : ∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx → ∀ off : Nat, off < PflOff.legStride.toNat →
      sPost.mem (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) (UInt64.ofNat j) + UInt64.ofNat off) =
      (serializeTx c metas signers ix df.percProgId).mem (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) (UInt64.ofNat j) + UInt64.ofNat off)) :
    ∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx → chainPflLegBytesEq c (commitTx c metas signers sPost) pKey j := by
  obtain ⟨pA, hPEq, _, hPSz, _, _, _⟩ := hAct
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have hIp := slotInfo c metas signers ix df.percProgId hB hjp hndP
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by rw [hOr, hPSz] at hIp; omega)
  have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; rw [hOr, hPSz] at hIp; omega
  rcases commitTx_accts_cases c metas signers sPost pKey with hRO | ⟨j', hj', hkj', hWrt', hnd', _⟩
  · intro j _ _ off _; unfold Chain.acctOrEmpty; rw [hRO]
  · have hjj : j' = jp := if h : j' = jp then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hjp h hnd' hndP)
    subst j'
    obtain ⟨pA', hPA', _, _, _, hRB, _, _, _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPEq jp hjp hkj hndP hWrt' hHdr.1 hHdr.2
    intro j hj hne off hoff
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h8 : MAX_LEGS.toNat = 8 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
    have hjN : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hoffN : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hLb := legPtrAt_toNat hNW (by rw [hjN]; exact hj)
    have hPtrEq : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) (UInt64.ofNat j) + UInt64.ofNat off =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + UInt64.ofNat (PflOff.headerSize.toNat + j * PflOff.legStride.toNat + off) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by rw [hLb, hjN, hoffN]; omega), hLb, hjN, hoffN, u64_add_ofNat_toNat_noWrap (by rw [h144, h104]; omega)]; rw [h144, h104]; omega
    let idx := PflOff.headerSize.toNat + j * PflOff.legStride.toNat + off
    have hLt : idx < pA.data.size := by rw [hPSz]; dsimp only [idx]; rw [h144, h104]; omega
    unfold Chain.acctOrEmpty; rw [hPA', hPEq, hRB idx hLt, ← hPtrEq, hMem j hj hne off hoff, hPtrEq,
      hIp.2.2.2.2.2.2.2.2 idx (by rw [hOr]; exact hLt), hOr]

private theorem commitTx_pfl_firewall_of_lock_balance (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hAct : ChainActivePflOk df u pKey c) {jp : Nat} (hjp : jp < metas.length) (hkj : (metas[jp]'hjp).key = pKey)
    (hndP : SlotND c metas signers jp hjp) (hHdr : SlotHdr c metas signers ix df.percProgId sPost jp)
    {slotIdx : UInt64} (hSlLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hBal :
      let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)
      let lp := Program.legPtrAt fData slotIdx
      let sPre := serializeTx c metas signers ix df.percProgId
      (sPost.readU64 (lp + LegOff.lockedMm)).toNat + (sPre.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (sPre.readU64 (lp + LegOff.lockedMm)).toNat + (sPost.readU64 (fData + PflOff.totalLockedMm)).toNat) :
    chainPflTotalCap c pKey - (chainPflFreeCap c pKey + chainPflLegLockedMm c pKey slotIdx.toNat) ≤
      chainPflTotalCap (commitTx c metas signers sPost) pKey := by
  obtain ⟨pA, hPEq, _, hPSz, _, _, _⟩ := hAct
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have hIp := slotInfo c metas signers ix df.percProgId hB hjp hndP
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by rw [hOr, hPSz] at hIp; omega)
  have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; rw [hOr, hPSz] at hIp; omega
  rcases commitTx_accts_cases c metas signers sPost pKey with hRO | ⟨j', hj', hkj', hWrt', hnd', _⟩
  · have hEq : chainPflTotalCap (commitTx c metas signers sPost) pKey = chainPflTotalCap c pKey := by
      unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty; rw [hRO]
    omega
  · have hjj : j' = jp := if h : j' = jp then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hjp h hnd' hndP)
    subst j'
    obtain ⟨pA', hPA', _, _, _, _, _, _, hR64, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPEq jp hjp hkj hndP hWrt' hHdr.1 hHdr.2
    have hPreCap := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp hndP PflOff.capital.toNat (by rw [hOr, hPSz]; decide)
    have hPreTLk := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp hndP PflOff.totalLockedMm.toNat (by rw [hOr, hPSz]; decide)
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h96 : LegOff.lockedMm.toNat = 96 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
    have hPreLLk := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp hndP
      (PflOff.headerSize.toNat + slotIdx.toNat * PflOff.legStride.toNat + LegOff.lockedMm.toNat) (by rw [hOr, hPSz, h144, h104, h96]; omega)
    rw [hOr] at hPreCap hPreTLk hPreLLk
    have hLb := legPtrAt_toNat hNW hSlLt
    have hPtr96 : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) slotIdx + LegOff.lockedMm =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + UInt64.ofNat (PflOff.headerSize.toNat + slotIdx.toNat * PflOff.legStride.toNat + LegOff.lockedMm.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by rw [hLb]; omega), hLb, u64_add_ofNat_toNat_noWrap (by rw [h144, h104, h96]; omega)]; rw [h144, h104, h96]; omega
    have hFw := firewall_of_lock_balance
      (F₀ := ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.capital)).toNat)
      (F₁ := (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.capital)).toNat) hBal
    unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked chainPflLegLockedMm Chain.acctOrEmpty
    rw [hPEq, hPA', hR64 PflOff.capital.toNat (by rw [hPSz]; decide), hR64 PflOff.totalLockedMm.toNat (by rw [hPSz]; decide),
        show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl]
    rw [show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl] at hPreCap
    rw [show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl] at hPreTLk
    rw [← hPreCap, ← hPreTLk, ← hPreLLk, ← hPtr96]
    exact hFw

private theorem chain_active_leg_of_svm (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    {jm jp : Nat} (hjm : jm < metas.length) (hjp : jp < metas.length) (hndM : SlotND c metas signers jm hjm) (hndP : SlotND c metas signers jp hjp)
    (hkj : (metas[jp]'hjp).key = pKey) {sl : UInt64} (hLt : sl.toNat < MAX_LEGS.toNat)
    (hActive : (serializeTx c metas signers ix df.percProgId).readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + LegOff.active) ≠ 0)
    (hMkEq : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + LegOff.market) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))) :
    chainPflLegActive c pKey sl.toNat = true ∧ chainPflLegMarket c pKey sl.toNat = (metas[jm]'hjm).key := by
  obtain ⟨pA, hPEq, _, hPSz, _, _, _⟩ := hAct
  have hIp := slotInfo c metas signers ix df.percProgId hB hjp hndP
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by rw [hOr, hPSz] at hIp; omega)
  have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; rw [hOr, hPSz] at hIp; omega
  have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
  have h16 : LegOff.market.toNat = 16 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
  have hLb := legPtrAt_toNat hNW hLt
  have hLeg : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + UInt64.ofNat (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat) := by
    apply UInt64.toNat_inj.mp; rw [hLb, u64_add_ofNat_toNat_noWrap (by rw [h144, h104]; omega)]; rw [h144, h104]; omega
  constructor
  · unfold chainPflLegActive Chain.acctOrEmpty; rw [hPEq]
    have hByte := hIp.2.2.2.2.2.2.2.2 (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.active.toNat)
      (by rw [hOr, hPSz, h144, h104]; have : LegOff.active.toNat = 0 := rfl; omega)
    rw [hOr, show LegOff.active.toNat = 0 from rfl, Nat.add_zero] at hByte
    rw [hLeg, show LegOff.active = (0 : UInt64) from rfl, u64_add_0] at hActive
    change (serializeTx c metas signers ix df.percProgId).mem _ ≠ 0 at hActive
    rw [hByte] at hActive; exact bne_iff_ne.mpr (by simpa [LegOff.active] using hActive)
  · unfold chainPflLegMarket Chain.acctOrEmpty; rw [hPEq]
    have hOff := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP
      (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.market.toNat) (by rw [hOr, hPSz, h144, h104, h16]; omega)
    rw [hOr] at hOff
    have hPtrEq : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + LegOff.market =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + UInt64.ofNat (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.market.toNat) := by
      apply UInt64.toNat_inj.mp; rw [u64_add_toNat_noWrap (by rw [hLb]; omega), hLb, u64_add_ofNat_toNat_noWrap (by rw [h144, h104, h16]; omega)]; rw [h144, h104, h16]; omega
    rw [hPtrEq, hOff] at hMkEq; exact hMkEq.trans hIm.2.2.2.1

private theorem chain_slot_u8_eq (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : SlotND c metas signers j hj)
    (off : UInt64) (hFit : off.toNat < (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data off.toNat =
      (serializeTx c metas signers ix progId).readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := by
  have hI := slotInfo c metas signers ix progId hB hj hnd
  have hB' := hI.2.2.2.2.2.2.2.2 off.toNat hFit
  rw [UInt64.ofNat_toNat] at hB'; exact hB'.symm

private theorem chain_slot_u64_eq (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : SlotND c metas signers j hj)
    (off : UInt64) (hFit : off.toNat + 8 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    byteArrayReadU64 (c.acctOrEmpty (metas[j]'hj).key).data off.toNat =
      (serializeTx c metas signers ix progId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := by
  have h := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd off.toNat hFit
  rw [UInt64.ofNat_toNat] at h; exact h.symm

private theorem chain_pfl_leg_u8_eq (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    {jp : Nat} (hjp : jp < metas.length) (hndP : SlotND c metas signers jp hjp) (hkj : (metas[jp]'hjp).key = pKey)
    {sl off : UInt64} (hLt : sl.toNat < MAX_LEGS.toNat) (hOffLt : off.toNat < PflOff.legStride.toNat) :
    byteArrayRead (c.acctOrEmpty pKey).data (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + off.toNat) =
      (serializeTx c metas signers ix df.percProgId).readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + off) := by
  obtain ⟨pA, hPEq, _, hPSz, _, _, _⟩ := hAct
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have hIp := slotInfo c metas signers ix df.percProgId hB hjp hndP
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by rw [hOr, hPSz] at hIp; omega)
  have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; rw [hOr, hPSz] at hIp; omega
  have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
  have h8 : MAX_LEGS.toNat = 8 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
  have hLb := legPtrAt_toNat hNW hLt
  have hPtrEq : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + off =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + UInt64.ofNat (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + off.toNat) := by
    apply UInt64.toNat_inj.mp; rw [u64_add_toNat_noWrap (by rw [hLb]; omega), hLb, u64_add_ofNat_toNat_noWrap (by rw [h144, h104]; omega)]; rw [h144, h104]; omega
  rw [← hkj, hPtrEq]
  exact (hIp.2.2.2.2.2.2.2.2 (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + off.toNat) (by rw [hOr, hPSz, h144, h104]; omega)).symm

private theorem chain_pfl_leg_u64_eq (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    {jp : Nat} (hjp : jp < metas.length) (hndP : SlotND c metas signers jp hjp) (hkj : (metas[jp]'hjp).key = pKey)
    {sl off : UInt64} (hLt : sl.toNat < MAX_LEGS.toNat) (hOffFit : off.toNat + 8 ≤ PflOff.legStride.toNat) :
    byteArrayReadU64 (c.acctOrEmpty pKey).data (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + off.toNat) =
      (serializeTx c metas signers ix df.percProgId).readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + off) := by
  obtain ⟨pA, hPEq, _, hPSz, _, _, _⟩ := hAct
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have hIp := slotInfo c metas signers ix df.percProgId hB hjp hndP
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by rw [hOr, hPSz] at hIp; omega)
  have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; rw [hOr, hPSz] at hIp; omega
  have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
  have h8 : MAX_LEGS.toNat = 8 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
  have hLb := legPtrAt_toNat hNW hLt
  have hPtrEq : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + off =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + UInt64.ofNat (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + off.toNat) := by
    apply UInt64.toNat_inj.mp; rw [u64_add_toNat_noWrap (by rw [hLb]; omega), hLb, u64_add_ofNat_toNat_noWrap (by rw [h144, h104]; omega)]; rw [h144, h104]; omega
  rw [← hkj, hPtrEq]
  exact (serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp hndP (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + off.toNat) (by rw [hOr, hPSz, h144, h104]; omega)).symm

private theorem parseStrict7_slots_bounded (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {dexKey : Pubkey} {jd : Nat} (hjd : jd < metas.length) (hndD : SlotND c metas signers jd hjd)
    (hDexEq : (metas[jd]'hjd).key = dexKey) {n : UInt64} {ixS : LeanSVM.ByteSlice} {progPtr : Ptr}
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) =
      .ok (n, accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd, ixS, progPtr) (serializeTx c metas signers ix progId))
    {hCpi : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)}
    {a0 a1 a2 a3 a4 a5 a6 : AccountView} {ix' : LeanSVM.ByteSlice} {pid' : Ptr}
    (hP7 : parseStrict7 ACC_MEM_LO PErr.aliasedAccounts { serializeTx c metas signers ix progId with cpiHandler := hCpi } =
      .ok (a0, a1, a2, a3, a4, a5, a6, ix', pid') { serializeTx c metas signers ix progId with cpiHandler := hCpi }) :
    ∃ (n' : UInt64) (j0 : Nat) (hj0 : j0 < metas.length), a0 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0 ∧ SlotND c metas signers j0 hj0 ∧ (metas[j0]'hj0).key = dexKey ∧
    ∃ (j1 : Nat) (hj1 : j1 < metas.length), a1 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1 ∧ SlotND c metas signers j1 hj1 ∧
    ∃ (j2 : Nat) (hj2 : j2 < metas.length), a2 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2 ∧ SlotND c metas signers j2 hj2 ∧
    ∃ (j3 : Nat) (hj3 : j3 < metas.length), a3 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j3 ∧ SlotND c metas signers j3 hj3 ∧
    ∃ (j4 : Nat) (hj4 : j4 < metas.length), a4 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j4 ∧ SlotND c metas signers j4 hj4 ∧
    ∃ (j5 : Nat) (hj5 : j5 < metas.length), a5 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j5 ∧ SlotND c metas signers j5 hj5 ∧
    ∃ (j6 : Nat) (hj6 : j6 < metas.length), a6 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j6 ∧ SlotND c metas signers j6 hj6 ∧
    Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n', a0, ix', pid') (serializeTx c metas signers ix progId) := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hEqP7 : parseStrict7 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c metas signers ix progId) =
      .ok (a0, a1, a2, a3, a4, a5, a6, ix', pid') (serializeTx c metas signers ix progId) := by
    have hC := (ChainOpFrames.cfs_parseStrict7 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler _ _ _ hP7
    rwa [with_cpi_default hRes.2.2.1] at hC
  obtain ⟨n', h0', r0, r1, r2, r3, r4, r5, r6⟩ := UserSecurity.parseStrict7_reach hEqP7
  have ⟨d0, d1, d2, d3, d4, d5, d6⟩ := parseStrict7_nonDup hEqP7
  obtain ⟨j0, hj0, hA0, _, f0⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r0
  obtain ⟨j1, hj1, hA1, _, f1⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r1
  obtain ⟨j2, hj2, hA2, _, f2⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r2
  obtain ⟨j3, hj3, hA3, _, f3⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r3
  obtain ⟨j4, hj4, hA4, _, f4⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r4
  obtain ⟨j5, hj5, hA5, _, f5⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r5
  obtain ⟨j6, hj6, hA6, _, f6⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0' r6
  have hDex0 : (metas[j0]'hj0).key = dexKey := by
    have hE := h0.symm.trans h0'; injection hE with hT
    have hP0 : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd :=
      hA0.symm.trans (congrArg (fun t => t.2.1) hT).symm
    rw [← (slotInfo c metas signers ix progId hB hj0 (f0 d0)).2.2.2.1, hP0, (slotInfo c metas signers ix progId hB hjd hndD).2.2.2.1]; exact hDexEq
  exact ⟨n', j0, hj0, hA0, f0 d0, hDex0, j1, hj1, hA1, f1 d1, j2, hj2, hA2, f2 d2, j3, hj3, hA3, f3 d3, j4, hj4, hA4, f4 d4, j5, hj5, hA5, f5 d5, j6, hj6, hA6, f6 d6, h0'⟩

private theorem pKey_unch_of_2data_2spl (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hAct : ChainActivePflOk df u pKey c)
    {j1 j2 jt1 jt2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length) (hjt1 : jt1 < metas.length) (hjt2 : jt2 < metas.length)
    (hnd1 : SlotND c metas signers j1 hj1) (hnd2 : SlotND c metas signers j2 hj2) (hndT1 : SlotND c metas signers jt1 hjt1) (hndT2 : SlotND c metas signers jt2 hjt2)
    {sz1 sz2 : Nat} (hSz1 : (c.acctOrEmpty (metas[j1]'hj1).key).data.size = sz1) (hSz2 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size = sz2)
    (hT1Own : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt1)) = splTokenProgId)
    (hT2Own : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt2)) = splTokenProgId)
    (hNe1 : (metas[j1]'hj1).key ≠ pKey) (hNe2 : (metas[j2]'hj2).key ≠ pKey)
    (hGenFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1)) sz1 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2)) sz2 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt1) 253 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt2) 253 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  refine noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
    (Mut := fun j => j = j1 ∨ j = j2 ∨ j = jt1 ∨ j = jt2) (fun j hj hnd hNot => ?_) pKey fun old hOld j hj hkj hnd hMut => ?_)
  · have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hStep : ∀ (x : UInt64), ACC_MEM_LO.toNat ≤ x.toNat →
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hxLo h1 h2 => by
      have hN1 := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj1 (fun h => hNot (Or.inl h)) hnd hnd1 x h1 h2).1; rw [hSz1] at hN1
      have hN2 := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj2 (fun h => hNot (Or.inr (Or.inl h))) hnd hnd2 x h1 h2).1; rw [hSz2] at hN2
      exact hGenFrame x hxLo hN1 hN2
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjt1 (fun h => hNot (Or.inr (Or.inr (Or.inl h)))) hnd hndT1 x h1 h2).2.2.1
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjt2 (fun h => hNot (Or.inr (Or.inr (Or.inr h)))) hnd hndT2 x h1 h2).2.2.1
    exact ⟨⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hStep x hb.1 (by omega) (by omega),
            fun x hx => let hb := hNB.1 x (Or.inr hx); hStep x hb.1 (by omega) (by omega)⟩,
           fun x hx => let hb := hNB.2 x hx; hStep x hb.1 (by omega) (by omega)⟩
  · have hPOwn := (pfl_sz_own hAct hOld).2.1
    have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    rcases hMut with rfl | rfl | rfl | rfl
    · exact hNe1 hkj
    · exact hNe2 hkj
    · exact df.percProgNeSpl (hPOwn.symm.trans (hOr ▸ ((slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.symm.trans hT1Own)))
    · exact df.percProgNeSpl (hPOwn.symm.trans (hOr ▸ ((slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.symm.trans hT2Own)))

private theorem pKey_unch_of_mkt_only (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hAct : ChainActivePflOk df u pKey c) {jm : Nat} (hjm : jm < metas.length) (hndM : SlotND c metas signers jm hjm)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hFrame : ∀ x : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) :=
  noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
    (Mut := fun j => j = jm) (fun j hj hnd hne =>
      ⟨⟨fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inl hx)).1
          (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inl hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _)),
        fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inr hx)).1
          (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inr hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _))⟩,
       fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
          (data_not_other_data c metas signers ix df.percProgId hB hj hjm hne hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))⟩)
    pKey fun old hOld j hj hkj _ hEq => by
      subst hEq; have hPSz := (pfl_sz_own hAct hOld).1
      unfold Chain.acctOrEmpty at hMSz; rw [hkj, hOld, hPSz] at hMSz; exact absurd hMSz (by decide))

private theorem pKey_unch_of_kernelRel1_ne (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hAct : ChainActivePflOk df u pKey c) {jd jm jp : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length)
    (hndD : SlotND c metas signers jd hjd) (hndM : SlotND c metas signers jm hjm) (hndP : SlotND c metas signers jp hjp)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat)
    (hNe : (metas[jp]'hjp).key ≠ pKey)
    (hRel : UserSecurity.KernelRel1 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp))
      (serializeTx c metas signers ix df.percProgId) sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) :=
  noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
    (Mut := fun j => j = jd ∨ j = jm ∨ j = jp) (fun j hj hnd hNot =>
      ⟨⟨fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inl hx)).1
          (hdr_not_data c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inl hx) DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inl hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inl hx) PflOff.size (by rw [hPSz]; exact Nat.le_refl _)),
        fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inr hx)).1
          (hdr_not_data c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inr hx) DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inr hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inr hx) PflOff.size (by rw [hPSz]; exact Nat.le_refl _))⟩,
       fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
          (data_not_other_data c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
          (data_not_other_data c metas signers ix df.percProgId hB hj hjm (fun h => hNot (Or.inr (Or.inl h))) hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
          (data_not_other_data c metas signers ix df.percProgId hB hj hjp (fun h => hNot (Or.inr (Or.inr h))) hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _))⟩)
    pKey fun old hOld j hj hkj _ hMut => by
      have hPSz0 := (pfl_sz_own hAct hOld).1; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      rcases hMut with rfl | rfl | rfl
      · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
      · rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide)
      · exact hNe hkj)

private theorem pKey_unch_of_kernelRel2_ne (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hAct : ChainActivePflOk df u pKey c) {jd jm jp1 jp2 : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length)
    (hjp1 : jp1 < metas.length) (hjp2 : jp2 < metas.length)
    (hndD : SlotND c metas signers jd hjd) (hndM : SlotND c metas signers jm hjm)
    (hndP1 : SlotND c metas signers jp1 hjp1) (hndP2 : SlotND c metas signers jp2 hjp2)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hP1Sz : (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size = PflOff.size.toNat)
    (hP2Sz : (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size = PflOff.size.toNat)
    (hNe1 : (metas[jp1]'hjp1).key ≠ pKey) (hNe2 : (metas[jp2]'hjp2).key ≠ pKey)
    (hRel : UserSecurity.KernelRel2 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2))
      (serializeTx c metas signers ix df.percProgId) sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) :=
  noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
    (Mut := fun j => j = jd ∨ j = jm ∨ j = jp1 ∨ j = jp2) (fun j hj hnd hNot =>
      ⟨⟨fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inl hx)).1
          (hdr_not_data c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inl hx) DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inl hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjp1 hnd hndP1 (Or.inl hx) PflOff.size (by rw [hP1Sz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjp2 hnd hndP2 (Or.inl hx) PflOff.size (by rw [hP2Sz]; exact Nat.le_refl _)),
        fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inr hx)).1
          (hdr_not_data c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inr hx) DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inr hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjp1 hnd hndP1 (Or.inr hx) PflOff.size (by rw [hP1Sz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjp2 hnd hndP2 (Or.inr hx) PflOff.size (by rw [hP2Sz]; exact Nat.le_refl _))⟩,
       fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
          (data_not_other_data c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
          (data_not_other_data c metas signers ix df.percProgId hB hj hjm (fun h => hNot (Or.inr (Or.inl h))) hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
          (data_not_other_data c metas signers ix df.percProgId hB hj hjp1 (fun h => hNot (Or.inr (Or.inr (Or.inl h)))) hnd hndP1 hx PflOff.size (by rw [hP1Sz]; exact Nat.le_refl _))
          (data_not_other_data c metas signers ix df.percProgId hB hj hjp2 (fun h => hNot (Or.inr (Or.inr (Or.inr h)))) hnd hndP2 hx PflOff.size (by rw [hP2Sz]; exact Nat.le_refl _))⟩)
    pKey fun old hOld j hj hkj _ hMut => by
      have hPSz0 := (pfl_sz_own hAct hOld).1; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      rcases hMut with rfl | rfl | rfl | rfl
      · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
      · rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide)
      · exact hNe1 hkj
      · exact hNe2 hkj)

private theorem hdr_of_kernelRel1 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) {jd jm jp j : Nat}
    (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length) (hj : j < metas.length)
    (hndD : SlotND c metas signers jd hjd) (hndM : SlotND c metas signers jm hjm) (hndP : SlotND c metas signers jp hjp) (hnd : SlotND c metas signers j hj)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat)
    (hRel : UserSecurity.KernelRel1 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp))
      (serializeTx c metas signers ix progId) sPost) :
    SlotHdr c metas signers ix progId sPost j :=
  ⟨fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix progId hB hj hnd).1 x (Or.inl hx)).1
      (hdr_not_data c metas signers ix progId hB hj hjd hnd hndD (Or.inl hx) DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix progId hB hj hjm hnd hndM (Or.inl hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix progId hB hj hjp hnd hndP (Or.inl hx) PflOff.size (by rw [hPSz]; exact Nat.le_refl _)),
   fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix progId hB hj hnd).1 x (Or.inr hx)).1
      (hdr_not_data c metas signers ix progId hB hj hjd hnd hndD (Or.inr hx) DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix progId hB hj hjm hnd hndM (Or.inr hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix progId hB hj hjp hnd hndP (Or.inr hx) PflOff.size (by rw [hPSz]; exact Nat.le_refl _))⟩

private theorem hdr_of_kernelRel2 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) {jd jm jp1 jp2 j : Nat}
    (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp1 : jp1 < metas.length) (hjp2 : jp2 < metas.length) (hj : j < metas.length)
    (hndD : SlotND c metas signers jd hjd) (hndM : SlotND c metas signers jm hjm)
    (hndP1 : SlotND c metas signers jp1 hjp1) (hndP2 : SlotND c metas signers jp2 hjp2) (hnd : SlotND c metas signers j hj)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hP1Sz : (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size = PflOff.size.toNat)
    (hP2Sz : (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size = PflOff.size.toNat)
    (hRel : UserSecurity.KernelRel2 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2))
      (serializeTx c metas signers ix progId) sPost) :
    SlotHdr c metas signers ix progId sPost j :=
  ⟨fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix progId hB hj hnd).1 x (Or.inl hx)).1
      (hdr_not_data c metas signers ix progId hB hj hjd hnd hndD (Or.inl hx) DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix progId hB hj hjm hnd hndM (Or.inl hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix progId hB hj hjp1 hnd hndP1 (Or.inl hx) PflOff.size (by rw [hP1Sz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix progId hB hj hjp2 hnd hndP2 (Or.inl hx) PflOff.size (by rw [hP2Sz]; exact Nat.le_refl _)),
   fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix progId hB hj hnd).1 x (Or.inr hx)).1
      (hdr_not_data c metas signers ix progId hB hj hjd hnd hndD (Or.inr hx) DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix progId hB hj hjm hnd hndM (Or.inr hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix progId hB hj hjp1 hnd hndP1 (Or.inr hx) PflOff.size (by rw [hP1Sz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix progId hB hj hjp2 hnd hndP2 (Or.inr hx) PflOff.size (by rw [hP2Sz]; exact Nat.le_refl _))⟩

/-- Single-step bounded ledger postcondition: preserves `ChainVaultMetaOk`, `ChainDexMktRewBpsLe`,
    active-or-owner-closed portfolio invariant, AND emits a concrete `BoundedStepEvent` carrying
    non-tautological on-chain bounds (`BoundedEventValid`) with ZERO arbitrary `capDelta : Int`. -/
def BoundedStepPost (df : DeploymentFacts) (u pKey : Pubkey)
    (c c' : Chain) (signers : List Pubkey) : Prop :=
  ChainVaultMetaOk df c' ∧
  ChainDexMktRewBpsLe df c' ∧
  (ChainActivePflOk df u pKey c' ∨
    (u ∈ signers ∧ ChainClosedPflOk df pKey c' ∧ chainPflTotalCap c pKey = 0)) ∧
  ∃ ev : BoundedStepEvent,
    BoundedEventValid df u pKey signers c c' ev ∧
    (ChainClosedPflOk df pKey c' → ev = .closedFlat)

private theorem boundedStepPost_of_activeStepPost {df : DeploymentFacts} {u pKey : Pubkey}
    {c c' : Chain} {signers : List Pubkey}
    (hAct : ActiveStepPost df u pKey c c' signers)
    (hEv : ∃ ev : BoundedStepEvent,
      BoundedEventValid df u pKey signers c c' ev ∧
      (ChainClosedPflOk df pKey c' → ev = .closedFlat)) :
    BoundedStepPost df u pKey c c' signers :=
  ⟨hAct.1, hAct.2.1, hAct.2.2.1, hEv⟩

private theorem ev_of_noop {df : DeploymentFacts} {u pKey : Pubkey} {signers : List Pubkey} {c c' : Chain}
    (h : BoundedEventValid df u pKey signers c c' .noop ∧ ¬ ChainClosedPflOk df pKey c') :
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c c' ev ∧ (ChainClosedPflOk df pKey c' → ev = .closedFlat) :=
  ⟨.noop, h.1, fun hCl => (h.2 hCl).elim⟩

/-! ### Per-Opcode Bounded Event Witnesses (All 24 Opcodes) -/

private theorem op0_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨_, dex, admin, vp, _, _, h0, hRD, hRA, hRV, ndD, ndA, ndV, _, hDLen, hVLen0, _, hFrame⟩ :=
    op0_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨ja, hja, rfl, _, hndAFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRA
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndA := hndAFn ndA; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hVSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjv hndV hVLen0
  refine noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
    (Mut := fun j => j = jd ∨ j = jv) (fun j hj hnd hNot => ?_) pKey fun old hOld j hj hkj _ hMut => ?_)
  · have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hStep := fun (x : UInt64) hxLo h1 h2 hOwn => by
      have hNotD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD x h1 h2).1; rw [hDSz] at hNotD
      exact hFrame x hxLo hNotD (if h : j = ja then h ▸ hOwn else (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hja h hnd hndA x h1 h2).2.2.2.1)
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => hNot (Or.inr h)) hnd hndV x h1 h2).2.2.1
    exact ⟨⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hStep x hb.1 (by omega) (by omega) hb.2.2.2.2.2.1,
            fun x hx => let hb := hNB.1 x (Or.inr hx); hStep x hb.1 (by omega) (by omega) hb.2.2.2.2.2.1⟩,
           fun x hx => let hb := hNB.2 x hx; hStep x hb.1 (by omega) (by omega) hb.2.2.2.1⟩
  · have hPSz0 := (pfl_sz_own hAct hOld).1; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    rcases hMut with rfl | rfl
    · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
    · rw [hOr, hPSz0] at hVSz; exact absurd hVSz (by decide)

private theorem op2_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨_, dex, mkt, _, cTok, fvTok, _, _, cf, h0, hRD, hRM, _, hRCT, hRFV,
    ndD, ndM, _, ndCT, ndFV, _, hDLen, hMLen, _, _, _, _, hCf0, hCfNe0⟩ :=
    op2_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jct, hjct, rfl, _, hndCTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRCT
  obtain ⟨jfv, hjfv, rfl, _, hndFVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRFV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndCT := hndCTFn ndCT; have hndFV := hndFVFn ndFV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hFitNM : DexOff.nextMarketId.toNat + (8 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jd]'hjd).key).data.size := by rw [hDSz]; decide
  refine noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
    (Mut := fun j => j = jd ∨ j = jm ∨ (cf ≠ 0 ∧ (j = jct ∨ j = jfv))) (fun j hj hnd hNot => ?_) pKey fun old hOld j hj hkj hnd hMut => ?_)
  · have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hNeD : j ≠ jd := fun h => hNot (Or.inl h)
    have hNeM : j ≠ jm := fun h => hNot (Or.inr (Or.inl h))
    have hStep := fun (x : UInt64) hxLo h1 h2 hNotNM => by
      have hNotM := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x h1 h2).1; rw [hMSz] at hNotM
      by_cases hcf : cf = 0
      · exact hCf0 hcf x hxLo hNotNM hNotM
      · exact (hCfNe0 hcf).2.2.2.2.2.2.1 x hxLo hNotNM hNotM
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjct (fun h => hNot (Or.inr (Or.inr ⟨hcf, Or.inl h⟩))) hnd hndCT x h1 h2).2.2.1
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjfv (fun h => hNot (Or.inr (Or.inr ⟨hcf, Or.inr h⟩))) hnd hndFV x h1 h2).2.2.1
    exact ⟨⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hStep x hb.1 (by omega) (by omega) (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inl hx) DexOff.nextMarketId 8 hFitNM),
            fun x hx => let hb := hNB.1 x (Or.inr hx); hStep x hb.1 (by omega) (by omega) (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inr hx) DexOff.nextMarketId 8 hFitNM)⟩,
           fun x hx => let hb := hNB.2 x hx; hStep x hb.1 (by omega) (by omega) (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD hx DexOff.nextMarketId 8 hFitNM)⟩
  · have ⟨hPSz0, hPOwn, _⟩ := pfl_sz_own hAct hOld
    have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    rcases hMut with rfl | rfl | ⟨hcf, rfl | rfl⟩
    · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
    · rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide)
    · exact df.percProgNeSpl (hPOwn.symm.trans (hOr ▸ ((slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.symm.trans (hCfNe0 hcf).1)))
    · exact df.percProgNeSpl (hPOwn.symm.trans (hOr ▸ ((slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.symm.trans (hCfNe0 hcf).2.1)))

private theorem op4_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, _, hBody⟩ := UserSecurity.compiled_op4_updateOracle_spec_ext (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn (parseStrict2_nonDup hP2).1
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨_, _, _, _, _, _, hFrame, _⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  exact pKey_unch_of_mkt_only df c metas signers ix sPost hB hAct hjm hndM hMSz hFrame

private theorem op5_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  unfold Program.handleInitPortfolio at hCall
  obtain ⟨⟨dex, pfl, owner, ixS, progId⟩, s1, hP3, k1⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict3_ok_pure hP3; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, _, hPLen, hPMag0⟩ := UserSecurity.checkFreshAccount_ok_pure h5; subst s5
  obtain ⟨n, h0, _, _, hRD, hRP, _⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndP, _⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hBndD := (hWf n _ _ _ h0).1 _ hRD ndD; have hBndP := (hWf n _ _ _ h0).1 _ hRP ndP; rw [hDLen] at hBndD; rw [hPLen] at hBndP
  have hDD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by have : DexOff.size.toNat = 208 := rfl; omega)
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by have : PflOff.size.toNat = 976 := rfl; omega)
  have hDNext := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (b := DexOff.nextPortfolioId)
    (by have : DexOff.size.toNat = 208 := rfl; have : DexOff.nextPortfolioId.toNat = 144 := rfl; omega)
  have hP976 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega
  let R (x : UInt64) : Prop := inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextPortfolioId) 8 x ∨
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.size.toNat x
  have hCfs : CpiFreeSpec R 0 (do
      let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
      let pid ← loadU64 dData DexOff.nextPortfolioId; storeU64 dData DexOff.nextPortfolioId (← checkedAdd64 pid 1)
      let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)
      Program.zeroWordsLoop fData 0 (PflOff.size >>> 3)
      storeU32 fData PflOff.magic MAGIC_PORTFOLIO; storeU8 fData PflOff.legCount 0; storeU64 fData PflOff.portfolioId pid
      pubkeyCopy (fData + PflOff.dex) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      pubkeyCopy (fData + PflOff.owner) (AccountView.keyPtr owner)) :=
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun pid1 =>
    cfs_bind0 (cfs_rawStoreU64 _ pid1 (by rw [hDNext, hDD]; have : DexOff.nextPortfolioId.toNat = 144 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) (fun _ _ hx => Or.inl hx)) fun _ =>
    cfs_bind0 (cfs_zeroWordsLoop_in (sz := PflOff.size.toNat) hP976 (fun _ hx => Or.inr hx) (PflOff.size >>> 3).toNat 0 (PflOff.size >>> 3) rfl (by decide)) fun _ =>
    cfs_bind0 (cfs_storeU32_in (sz := PflOff.size.toNat) (Nat.le_of_lt hP976) (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    cfs_bind0 (cfs_storeU8_in (sz := PflOff.size.toNat) (Nat.le_of_lt hP976) (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.size.toNat) (Nat.le_of_lt hP976) (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    cfs_bind0 (cfs_pubkeyCopy_in (sz := PflOff.size.toNat) (Nat.le_of_lt hP976) (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    cfs_pubkeyCopy_in (sz := PflOff.size.toNat) (Nat.le_of_lt hP976) (by decide) (fun _ hx => Or.inr hx)
  have hFrame := (hCfs.2 _ () sPost (Nat.zero_le _) (by rw [hRes.1]; decide) k5).2.2.2.2
  have hFitNP : DexOff.nextPortfolioId.toNat + (8 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jd]'hjd).key).data.size := by rw [hDSz]; decide
  refine noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
    (Mut := fun j => j = jd ∨ j = jp) (fun j hj hnd hNot => ?_) pKey fun old hOld j hj hkj hnd hMut => ?_)
  · refine ⟨⟨fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inl hx)).1 (fun h => h.elim
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inl hx) DexOff.nextPortfolioId 8 hFitNP)
        (hdr_not_data c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inl hx) PflOff.size (by rw [hPSz]; exact Nat.le_refl _))),
      fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inr hx)).1 (fun h => h.elim
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inr hx) DexOff.nextPortfolioId 8 hFitNP)
        (hdr_not_data c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inr hx) PflOff.size (by rw [hPSz]; exact Nat.le_refl _)))⟩,
      fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1 (fun h => h.elim
        (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.nextPortfolioId 8 hFitNP)
        (data_not_other_data c metas signers ix df.percProgId hB hj hjp (fun h => hNot (Or.inr h)) hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _)))⟩
  · have ⟨hPSz0, _, hPMag⟩ := pfl_sz_own hAct hOld; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    rcases hMut with rfl | rfl
    · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
    · have hM := slot_magic_read c metas signers ix df.percProgId hB hj hnd hOr (by rw [hPSz0]; decide)
      rw [hM, show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hPMag0; exact absurd hPMag0 (by decide)

private theorem op6_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleDepositCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) ev ∧
      (ChainClosedPflOk df pKey (commitTx c metas signers sPost) → ev = .closedFlat) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨_, dex, pfl, _, ownerTok, vaultPda, _, _, h0, hRD, hRP, _, hROT, hRV,
    ndD, ndP, _, ndOT, ndV, _, hDLen, hPLen, hPflDex, hVpLink, hOTOwnPre, hVpOwnPre, _, _, _, hSwap, hGenFrame, _⟩ :=
    op6_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  obtain ⟨jot, hjot, rfl, _, hndOTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hROT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndOT := hndOTFn ndOT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · obtain ⟨_, _, hVpNat0, _, _⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv hndD hndV hDexEq hVpLink
    obtain ⟨_, _, _, _, _, _, _, _, _, amt, hP7, _, _, hDLen', _, _, hPLen', _, _, _, hVpLink', _, _, ⟨_, hOTSZ⟩, ⟨_, hVpSZ⟩, hPos, hBody⟩ :=
      UserSecurity.compiled_op6_depositCollateral_spec (safeSplLaw df.dexKey df.vaultPdaKey) (hSwap df.dexKey df.vaultPdaKey hVpNat0)
    rw [readU64_with_cpi] at hDLen' hPLen' hOTSZ hVpSZ; simp only [user_readPubkey_with_cpi] at hVpLink'
    obtain ⟨_, jd', hjd', rfl, hndD', hDexEq', jp', hjp', rfl, hndP', _, _, rfl, _, jot', hjot', rfl, hndOT', _, _, rfl, _, jv', hjv', rfl, hndV', _, _, rfl, _, _⟩ :=
      parseStrict7_slots_bounded c metas signers ix df.percProgId hB hjd hndD hDexEq h0 hP7
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp' hndP' hPLen'
    have hOTSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjot' hndOT' hOTSZ
    have hVSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjv' hndV' hVpSZ
    have hDNeP : jd' ≠ jp' := fun h => by subst h; rw [hDSz'] at hPSz'; exact absurd hPSz' (by decide)
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hDNeOT : jd' ≠ jot' := fun h => by subst h; rw [hDSz'] at hOTSz'; exact absurd hOTSz' (by decide)
    have hPNeV : jp' ≠ jv' := fun h => by subst h; rw [hPSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hPNeOT : jp' ≠ jot' := fun h => by subst h; rw [hPSz'] at hOTSz'; exact absurd hOTSz' (by decide)
    obtain ⟨_, _, _, hPflCap', _, _, _, _, _, _, _, _, _, hPflMeta', hFrame'⟩ :=
      hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide))
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp' hndP' (sz := PflOff.size) (by rw [hPSz']; decide))
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide))
        (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjot' hndOT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hOTSz']; decide))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjp' hDNeP hndD' hndP' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hPSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjot' hDNeOT hndD' hndOT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hOTSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjv' hPNeV hndP' hndV' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjot' hPNeOT hndP' hndOT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hOTSz'.symm))
    unfold UserSecurity.PflMetaEq at hPflMeta'
    simp only [readU32_with_cpi, user_readPubkey_with_cpi, pflCap_with_cpi] at hPflCap' hPflMeta' hFrame'
    have hHdrAll : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
      have hStep := fun x hx => hFrame' x (hNB.1 x hx).1
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd' hnd hndD' hx DexOff.vaultBalance 8 (by rw [hDSz']; decide))
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd' hnd hndD' hx DexOff.totalCapital 8 (by rw [hDSz']; decide))
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjp' hnd hndP' hx PflOff.capital 8 (by rw [hPSz']; decide))
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjv' hnd hndV' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjot' hnd hndOT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide))
        (Or.inr (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjot' hnd hndOT' hx 72 57 (by rw [hOTSz']; decide)))
      ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    by_cases hHit : (metas[jp']'hjp').key = pKey
    · have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 hjp' hHit hndP' (hHdrAll jp' hjp' hndP') hPflMeta'.1
      rcases commitTx_accts_cases c metas signers sPost pKey with hRO | ⟨j', hj', hkj', hWrt', hnd', _⟩
      · exact ev_of_noop (noop_of_ro hInv.2.2 hRO)
      · have hjj : j' = jp' := if h : j' = jp' then h else absurd (hkj'.trans hHit.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hjp' h hnd' hndP')
        subst j'
        obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hInv.2.2
        have hOr : c.acctOrEmpty (metas[jp']'hjp').key = pA := by unfold Chain.acctOrEmpty; rw [hHit, hPEq]
        obtain ⟨pA', hPA', _, _, _, _, _, _, hR64, _⟩ :=
          commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPEq jp' hjp' hHit hndP' hWrt' (hHdrAll jp' hjp' hndP').1 (hHdrAll jp' hjp' hndP').2
        have hCapPre : chainPflTotalCap c pKey = UserSecurity.pflCap (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) := by
          have hC := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp' hndP' PflOff.capital.toNat (by rw [hOr, hPSz0]; decide)
          have hL := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp' hndP' PflOff.totalLockedMm.toNat (by rw [hOr, hPSz0]; decide)
          rw [hOr, show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl] at hC
          rw [hOr, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl] at hL
          unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked UserSecurity.pflCap Chain.acctOrEmpty; rw [hPEq, hC, hL]
        have hCapPost : chainPflTotalCap (commitTx c metas signers sPost) pKey = UserSecurity.pflCap sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) := by
          unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked UserSecurity.pflCap Chain.acctOrEmpty
          rw [hPA', hR64 PflOff.capital.toNat (by rw [hPSz0]; decide), hR64 PflOff.totalLockedMm.toNat (by rw [hPSz0]; decide),
              show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl]
        have hLegsEq : chainPflAllLegsBytesEq c (commitTx c metas signers sPost) pKey :=
          commitTx_pfl_allLegs_eq_of_mem df c metas signers ix sPost hB hInv.2.2 hjp' hHit hndP' (hHdrAll jp' hjp' hndP') fun i hi1 hi2 => by
            have hIp := slotInfo c metas signers ix df.percProgId hB hjp' hndP'; rw [hPSz'] at hIp
            have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega)
            have hI := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) (k := i) (by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega)
            have hInP : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) (c.acctOrEmpty (metas[jp']'hjp').key).data.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + UInt64.ofNat i) := by
              unfold inSpanNat; rw [hI, hPSz']; omega
            have h88 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) (b := PflOff.capital)
              (by rw [hPD]; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
            exact hFrame' _ (by rw [hI, hPD]; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega)
              (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hjp' hjd' hDNeP.symm hndP' hndD' hInP DexOff.vaultBalance 8 (by rw [hDSz']; decide))
              (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hjp' hjd' hDNeP.symm hndP' hndD' hInP DexOff.totalCapital 8 (by rw [hDSz']; decide))
              (fun hin => by unfold UserSecurity.inSpan at hin; rw [hI, h88] at hin; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
              (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hjp' hjv' hPNeV hndP' hndV' hInP UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
              (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hjp' hjot' hPNeOT hndP' hndOT' hInP UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide))
              (Or.inr (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hjp' hjot' hPNeOT hndP' hndOT' hInP 72 57 (by rw [hOTSz']; decide)))
        exact ⟨.deposit amt.toNat, ⟨hPos, by rw [hCapPost, hPflCap', ← hCapPre], hLegsEq⟩, fun hCl => (hNotCl hCl).elim⟩
    · refine ev_of_noop (noop_of_acctDataUnch hInv.2.2 (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
        (Mut := fun j => j = jd' ∨ j = jp' ∨ j = jv' ∨ j = jot') (fun j hj hnd hNot => ?_) pKey fun old hOld j hj hkj _ hMut => ?_))
      · exact ⟨hHdrAll j hj hnd, fun x hx => hFrame' x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
          (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjd' (fun h => hNot (Or.inl h)) hnd hndD' hx DexOff.vaultBalance 8 (by rw [hDSz']; decide))
          (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjd' (fun h => hNot (Or.inl h)) hnd hndD' hx DexOff.totalCapital 8 (by rw [hDSz']; decide))
          (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjp' (fun h => hNot (Or.inr (Or.inl h))) hnd hndP' hx PflOff.capital 8 (by rw [hPSz']; decide))
          (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjv' (fun h => hNot (Or.inr (Or.inr (Or.inl h)))) hnd hndV' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
          (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjot' (fun h => hNot (Or.inr (Or.inr (Or.inr h)))) hnd hndOT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide))
          (Or.inr (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjot' (fun h => hNot (Or.inr (Or.inr (Or.inr h)))) hnd hndOT' hx 72 57 (by rw [hOTSz']; decide)))⟩
      · have hPSz0 := (pfl_sz_own hInv.2.2 hOld).1; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        rcases hMut with rfl | rfl | rfl | rfl
        · rw [hOr, hPSz0] at hDSz'; exact absurd hDSz' (by decide)
        · exact hHit hkj
        · rw [hOr, hPSz0] at hVSz'; exact absurd hVSz' (by decide)
        · rw [hOr, hPSz0] at hOTSz'; exact absurd hOTSz' (by decide)
  · exact ev_of_noop (pKey_unch_of_2data_2spl df c metas signers ix sPost hB hInv.2.2 hjd hjp hjot hjv hndD hndP hndOT hndV hDSz hPSz hOTOwnPre hVpOwnPre
      (fun hEq => by obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hInv.2.2; unfold Chain.acctOrEmpty at hDSz; rw [hEq, hPEq, hPSz0] at hDSz; exact absurd hDSz (by decide))
      (foreign_pfl_ne_pKey df c metas signers ix hB hInv.2.2 hjd hjp hndD hndP hDexEq hPflDex) hGenFrame)

private theorem op7_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) ev ∧
      (ChainClosedPflOk df pKey (commitTx c metas signers sPost) → ev = .closedFlat) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨_, dex, pfl, destTok, vaultPda, _, _, h0, hRD, hRP, hRDT, hRV,
    ndD, ndP, ndDT, ndV, hDLen, hPLen, hPflDex, hVpLink, hVpOwnPre, hDTOwnPre, _, _, _, hSwap, hGenFrame, _⟩ :=
    op7_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · obtain ⟨_, _, hVpNat0, hVpOwn32, hVpDel72⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72
    obtain ⟨dex', pfl', own', dt', mint', vp', tp', ix', pid', amt, hP7, hOwnSig', _, hDLen', _, _, hPLen', _, _, hOwnKey', _, hVpLink', _, hPos, hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op7_withdrawCollateral_spec (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
    obtain ⟨_, _, _, _, _, _, _, _, _, amt2, hP7b, _, _, _, _, hP7Body⟩ :=
      WithdrawAndExit.p7_active_user_withdraw_checks_and_exact_debit (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
    rw [hP7] at hP7b; cases hP7b
    rw [readU64_with_cpi] at hDLen' hPLen'; simp only [user_readPubkey_with_cpi] at hOwnKey' hVpLink'
    obtain ⟨_, jd', hjd', rfl, hndD', hDexEq', jp', hjp', rfl, hndP', jo', hjo', rfl, hndO', jdt', hjdt', rfl, hndDT', _, _, rfl, _, jv', hjv', rfl, hndV', jt', hjt', rfl, hndT', h0'⟩ :=
      parseStrict7_slots_bounded c metas signers ix df.percProgId hB hjd hndD hDexEq h0 hP7
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'
    have hPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp' hndP' hPLen'
    obtain ⟨_, hVSz', _, _, _⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd' hjv' hndD' hndV' hDexEq' (readPubkey_eq_of_user hVpLink')
    have hVBD := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide)
    have hVBP := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp' hndP' (sz := PflOff.size) (by rw [hPSz']; decide)
    have hVBT0 := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjt' hndT' (sz := 0) (Nat.zero_le _)
    have ⟨_, ⟨_, hDTSZ⟩⟩ := hTokAcc hVBD hVBP hVBT0
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := 0) (Nat.zero_le _))
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := 0) (Nat.zero_le _))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjv' hjp' hndV' hndP' (Nat.le_of_eq hPSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjd' hndDT' hndD' (Nat.le_of_eq hDSz'.symm))
      (slot_hdrDisj_any c metas signers ix df.percProgId hB hjdt' hjp' hndDT' hndP' (Nat.le_of_eq hPSz'.symm))
    rw [readU64_with_cpi] at hDTSZ; have hDTSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjdt' hndDT' hDTSZ
    have hDNeP : jd' ≠ jp' := fun h => by subst h; rw [hDSz'] at hPSz'; exact absurd hPSz' (by decide)
    have hDNeV : jd' ≠ jv' := fun h => by subst h; rw [hDSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hDNeDT : jd' ≠ jdt' := fun h => by subst h; rw [hDSz'] at hDTSz'; exact absurd hDTSz' (by decide)
    have hPNeV : jp' ≠ jv' := fun h => by subst h; rw [hPSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hPNeDT : jp' ≠ jdt' := fun h => by subst h; rw [hPSz'] at hDTSz'; exact absurd hDTSz' (by decide)
    have hVBV := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide)
    have hVBDT := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdt' hndDT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hDTSz']; decide)
    have hDP := slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjp' hDNeP hndD' hndP' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hPSz'.symm)
    have hDV := slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjv' hDNeV hndD' hndV' (li := DexOff.size) (lj := UserSecurity.SPL_TOKEN_SIZE) (Nat.le_of_eq hDSz'.symm) (by rw [hVSz']; decide)
    have hDDT := slot_disj_data_pair c metas signers ix df.percProgId hB hjd' hjdt' hDNeDT hndD' hndDT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hDTSz'.symm)
    have hPV := slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjv' hPNeV hndP' hndV' (li := PflOff.size) (lj := UserSecurity.SPL_TOKEN_SIZE) (Nat.le_of_eq hPSz'.symm) (by rw [hVSz']; decide)
    have hPDT := slot_disj_data_pair c metas signers ix df.percProgId hB hjp' hjdt' hPNeDT hndP' hndDT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hDTSz'.symm)
    have hTD := slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm)
    have hTP := slot_keyDisj_any c metas signers ix df.percProgId hB hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm)
    obtain ⟨_, _, _, hAmtCap, _, _, _, hPflCap', _, _, _, _, _, _, _, _, _, hPflMeta', _, _, hFrame'⟩ :=
      hBody hVBD hVBP hVBV hVBDT hVBT0 hDP hDV hDDT hPV hPDT hTD hTP
    have hProgInfo := parseIxOnly_progPtr_info c metas signers ix df.percProgId hB h0'
    obtain ⟨hAmtLeFC, hImOk, _, hCapPost7, hTLkPost7, _, _, _, _⟩ :=
      hP7Body hVBD hVBP hVBV hVBDT hVBT0 hProgInfo.1 (Nat.le_of_lt hProgInfo.2.1) hDP hDV hDDT hPV hPDT hTD hTP
    unfold UserSecurity.PflMetaEq at hPflMeta'
    simp only [readU64_with_cpi, readU32_with_cpi, user_readPubkey_with_cpi, pflCap_with_cpi] at hAmtCap hPflCap' hPflMeta' hFrame' hAmtLeFC hImOk hCapPost7 hTLkPost7
    have hAmtSame : amt.toNat = amt2.toNat := by
      unfold UserSecurity.pflCap at hPflCap'; rw [hCapPost7, hTLkPost7] at hPflCap'; omega
    have hHdrAll : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
      have hStep := fun x hx => hFrame' x (hNB.1 x hx).1
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd' hnd hndD' hx DexOff.vaultBalance 8 (by rw [hDSz']; decide))
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd' hnd hndD' hx DexOff.totalCapital 8 (by rw [hDSz']; decide))
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjp' hnd hndP' hx PflOff.capital 8 (by rw [hPSz']; decide))
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjv' hnd hndV' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjdt' hnd hndDT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
      ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    by_cases hHit : (metas[jp']'hjp').key = pKey
    · have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 hjp' hHit hndP' (hHdrAll jp' hjp' hndP') hPflMeta'.1
      have hSigU := signer_of_pflOwner_slot df c metas signers ix hB hInv.2.2 hjp' hjo' hndP' hndO' hHit hOwnSig' hOwnKey'
      rcases commitTx_accts_cases c metas signers sPost pKey with hRO | ⟨j', hj', hkj', hWrt', hnd', _⟩
      · exact ev_of_noop (noop_of_ro hInv.2.2 hRO)
      · have hjj : j' = jp' := if h : j' = jp' then h else absurd (hkj'.trans hHit.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hjp' h hnd' hndP')
        subst j'
        obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hInv.2.2
        have hOr : c.acctOrEmpty (metas[jp']'hjp').key = pA := by unfold Chain.acctOrEmpty; rw [hHit, hPEq]
        obtain ⟨pA', hPA', _, _, _, _, _, _, hR64, _⟩ :=
          commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPEq jp' hjp' hHit hndP' hWrt' (hHdrAll jp' hjp' hndP').1 (hHdrAll jp' hjp' hndP').2
        have hPreCap := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp' hndP' PflOff.capital.toNat (by rw [hOr, hPSz0]; decide)
        have hPreTLk := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp' hndP' PflOff.totalLockedMm.toNat (by rw [hOr, hPSz0]; decide)
        have hPreIm := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp' hndP' PflOff.totalIm.toNat (by rw [hOr, hPSz0]; decide)
        rw [hOr, show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl] at hPreCap
        rw [hOr, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl] at hPreTLk
        rw [hOr, show UInt64.ofNat PflOff.totalIm.toNat = PflOff.totalIm from rfl] at hPreIm
        have hCapEq : chainPflTotalCap (commitTx c metas signers sPost) pKey + amt.toNat = chainPflTotalCap c pKey := by
          unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty
          rw [hPA', hPEq, hR64 PflOff.capital.toNat (by rw [hPSz0]; decide), hR64 PflOff.totalLockedMm.toNat (by rw [hPSz0]; decide),
              show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl,
              hCapPost7, hTLkPost7, ← hPreCap, ← hPreTLk]; omega
        have hImLe : chainPflTotalIm c pKey ≤ chainPflTotalCap (commitTx c metas signers sPost) pKey := by
          unfold chainPflTotalIm chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty
          rw [hPA', hPEq, hR64 PflOff.capital.toNat (by rw [hPSz0]; decide), hR64 PflOff.totalLockedMm.toNat (by rw [hPSz0]; decide),
              show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl,
              hCapPost7, hTLkPost7, ← hPreIm]; exact hImOk
        have hLegsEq : chainPflAllLegsBytesEq c (commitTx c metas signers sPost) pKey :=
          commitTx_pfl_allLegs_eq_of_mem df c metas signers ix sPost hB hInv.2.2 hjp' hHit hndP' (hHdrAll jp' hjp' hndP') fun i hi1 hi2 => by
            have hIp := slotInfo c metas signers ix df.percProgId hB hjp' hndP'; rw [hPSz'] at hIp
            have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega)
            have hI := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) (k := i) (by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega)
            have hInP : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) (c.acctOrEmpty (metas[jp']'hjp').key).data.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + UInt64.ofNat i) := by
              unfold inSpanNat; rw [hI, hPSz']; omega
            have h88 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) (b := PflOff.capital)
              (by rw [hPD]; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
            exact hFrame' _ (by rw [hI, hPD]; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega)
              (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hjp' hjd' hDNeP.symm hndP' hndD' hInP DexOff.vaultBalance 8 (by rw [hDSz']; decide))
              (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hjp' hjd' hDNeP.symm hndP' hndD' hInP DexOff.totalCapital 8 (by rw [hDSz']; decide))
              (fun hin => by unfold UserSecurity.inSpan at hin; rw [hI, h88] at hin; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
              (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hjp' hjv' hPNeV hndP' hndV' hInP UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
              (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hjp' hjdt' hPNeDT hndP' hndDT' hInP UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
        exact ⟨.withdraw amt.toNat, ⟨hSigU, hPos, hCapEq, hImLe, hLegsEq⟩, fun hCl => (hNotCl hCl).elim⟩
    · refine ev_of_noop (noop_of_acctDataUnch hInv.2.2 (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
        (Mut := fun j => j = jd' ∨ j = jp' ∨ j = jv' ∨ j = jdt') (fun j hj hnd hNot => ?_) pKey fun old hOld j hj hkj _ hMut => ?_))
      · exact ⟨hHdrAll j hj hnd, fun x hx => hFrame' x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
          (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjd' (fun h => hNot (Or.inl h)) hnd hndD' hx DexOff.vaultBalance 8 (by rw [hDSz']; decide))
          (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjd' (fun h => hNot (Or.inl h)) hnd hndD' hx DexOff.totalCapital 8 (by rw [hDSz']; decide))
          (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjp' (fun h => hNot (Or.inr (Or.inl h))) hnd hndP' hx PflOff.capital 8 (by rw [hPSz']; decide))
          (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjv' (fun h => hNot (Or.inr (Or.inr (Or.inl h)))) hnd hndV' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
          (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjdt' (fun h => hNot (Or.inr (Or.inr (Or.inr h)))) hnd hndDT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))⟩
      · have hPSz0 := (pfl_sz_own hInv.2.2 hOld).1; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        rcases hMut with rfl | rfl | rfl | rfl
        · rw [hOr, hPSz0] at hDSz'; exact absurd hDSz' (by decide)
        · exact hHit hkj
        · rw [hOr, hPSz0] at hVSz'; exact absurd hVSz' (by decide)
        · rw [hOr, hPSz0] at hDTSz'; exact absurd hDTSz' (by decide)
  · exact ev_of_noop (pKey_unch_of_2data_2spl df c metas signers ix sPost hB hInv.2.2 hjd hjp hjv hjdt hndD hndP hndV hndDT hDSz hPSz hVpOwnPre hDTOwnPre
      (fun hEq => by obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hInv.2.2; unfold Chain.acctOrEmpty at hDSz; rw [hEq, hPEq, hPSz0] at hDSz; exact absurd hDSz (by decide))
      (foreign_pfl_ne_pKey df c metas signers ix hB hInv.2.2 hjd hjp hndD hndP hDexEq hPflDex) hGenFrame)

private theorem op8_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleDepositInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨_, dex, mkt, receipt, _, lpTok, vaultPda, _, _, h0, hRD, hRM, hRR, _, hRLT, hRV, ndD, ndM, _, ndLT, ndV,
    _, hDLen, hMLen, _, _, _, _, hLTOwnPre, hVpOwnPre, _, _, _, _, hGenOrRec, _⟩ :=
    op8_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jlt, hjlt, rfl, _, hndLTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  rcases hGenOrRec with hGen | ⟨ndR, hRLen, _, hGenR⟩
  · exact pKey_unch_of_2data_2spl df c metas signers ix sPost hB hAct hjd hjm hjlt hjv hndD hndM hndLT hndV hDSz hMSz hLTOwnPre hVpOwnPre
      (fun hEq => by obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hAct; unfold Chain.acctOrEmpty at hDSz; rw [hEq, hPEq, hPSz0] at hDSz; exact absurd hDSz (by decide))
      (fun hEq => by obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hAct; unfold Chain.acctOrEmpty at hMSz; rw [hEq, hPEq, hPSz0] at hMSz; exact absurd hMSz (by decide))
      (fun x hx h1 h2 h3 h4 => hGen x hx h1 (fun hin => h2 (by unfold inSpanNat at hin ⊢; have : MktOff.size.toNat = 416 := rfl; omega)) h3 h4)
  · obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRR
    have hndR := hndRFn ndR; have hRSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR hRLen
    refine noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
      (Mut := fun j => j = jd ∨ j = jm ∨ j = jr ∨ j = jlt ∨ j = jv) (fun j hj hnd hNot => ?_) pKey fun old hOld j hj hkj hnd hMut => ?_)
    · have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
      have hStep := fun (x : UInt64) hxLo h1 h2 => by
        have hND := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD x h1 h2).1; rw [hDSz] at hND
        have hNM := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm (fun h => hNot (Or.inr (Or.inl h))) hnd hndM x h1 h2).1; rw [hMSz] at hNM
        have hNR := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr (fun h => hNot (Or.inr (Or.inr (Or.inl h)))) hnd hndR x h1 h2).1; rw [hRSz] at hNR
        exact hGenR x hxLo hND (fun hin => hNM (by unfold inSpanNat at hin ⊢; have : MktOff.size.toNat = 416 := rfl; omega)) hNR
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt (fun h => hNot (Or.inr (Or.inr (Or.inr (Or.inl h))))) hnd hndLT x h1 h2).2.2.1
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => hNot (Or.inr (Or.inr (Or.inr (Or.inr h))))) hnd hndV x h1 h2).2.2.1
      exact ⟨⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hStep x hb.1 (by omega) (by omega),
              fun x hx => let hb := hNB.1 x (Or.inr hx); hStep x hb.1 (by omega) (by omega)⟩,
             fun x hx => let hb := hNB.2 x hx; hStep x hb.1 (by omega) (by omega)⟩
    · have ⟨hPSz0, hPOwn, _⟩ := pfl_sz_own hAct hOld; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      rcases hMut with rfl | rfl | rfl | rfl | rfl
      · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
      · rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide)
      · rw [hOr, hPSz0] at hRSz; exact absurd hRSz (by decide)
      · exact df.percProgNeSpl (hPOwn.symm.trans (hOr ▸ ((slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.symm.trans hLTOwnPre)))
      · exact df.percProgNeSpl (hPOwn.symm.trans (hOr ▸ ((slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.symm.trans hVpOwnPre)))

private theorem op9_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleWithdrawInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨_, dex, mkt, receipt, destTok, vaultPda, _, _, h0, hRD, hRM, hRR, hRDT, hRV, ndD, ndM, ndR, ndDT, ndV,
    hDLen, hMLen, _, hRLen, _, _, _, _, hNoCpiOrCpi⟩ :=
    op9_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRR
  obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndR := hndRFn ndR; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hRSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR hRLen
  refine noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
    (Mut := fun j => j = jd ∨ j = jm ∨ j = jr ∨
      ((LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt)) = splTokenProgId) ∧
       (j = jv ∨ j = jdt))) (fun j hj hnd hNot => ?_) pKey fun old hOld j hj hkj hnd hMut => ?_)
  · have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hStep : ∀ (x : UInt64), ACC_MEM_LO.toNat ≤ x.toNat →
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hxLo h1 h2 => by
      have hND := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD x h1 h2).1; rw [hDSz] at hND
      have hNM := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm (fun h => hNot (Or.inr (Or.inl h))) hnd hndM x h1 h2).1; rw [hMSz] at hNM
      have hNR := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr (fun h => hNot (Or.inr (Or.inr (Or.inl h)))) hnd hndR x h1 h2).1; rw [hRSz] at hNR
      rcases hNoCpiOrCpi with hNo | ⟨hVpO, hDTO, _, _, _, hCpiFr, _⟩
      · exact hNo x hxLo hND (fun hin => hNM (by unfold inSpanNat at hin ⊢; have : MktOff.size.toNat = 416 := rfl; omega)) hNR
      · exact hCpiFr x hxLo hND (fun hin => hNM (by unfold inSpanNat at hin ⊢; have : MktOff.size.toNat = 416 := rfl; omega)) hNR
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => hNot (Or.inr (Or.inr (Or.inr ⟨⟨hVpO, hDTO⟩, Or.inl h⟩)))) hnd hndV x h1 h2).2.2.1
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt (fun h => hNot (Or.inr (Or.inr (Or.inr ⟨⟨hVpO, hDTO⟩, Or.inr h⟩)))) hnd hndDT x h1 h2).2.2.1
    exact ⟨⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hStep x hb.1 (by omega) (by omega),
            fun x hx => let hb := hNB.1 x (Or.inr hx); hStep x hb.1 (by omega) (by omega)⟩,
           fun x hx => let hb := hNB.2 x hx; hStep x hb.1 (by omega) (by omega)⟩
  · have ⟨hPSz0, hPOwn, _⟩ := pfl_sz_own hAct hOld; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    rcases hMut with rfl | rfl | rfl | ⟨⟨hVpO, hDTO⟩, rfl | rfl⟩
    · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
    · rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide)
    · rw [hOr, hPSz0] at hRSz; exact absurd hRSz (by decide)
    · exact df.percProgNeSpl (hPOwn.symm.trans (hOr ▸ ((slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.symm.trans hVpO)))
    · exact df.percProgNeSpl (hPOwn.symm.trans (hOr ▸ ((slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.symm.trans hDTO)))

private theorem op10_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) ev ∧
      (ChainClosedPflOk df pKey (commitTx c metas signers sPost) → ev = .closedFlat) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨n, dex, mkt, pfl, _, _, slotIdx, h0, hN1, hN2, ndD, ndM, ndP, hSt, hSlLt, hBodyB⟩ :=
    compiled_op10_bounded_refreshLeg (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, _, _, _, _, _, _, h0', hn3, hN1', hN2', _, hDLen, _, _, hMLen, _, _, hPLen, _, _, _, _, hBodyK⟩ :=
    UserSecurity.compiled_op10_refreshLeg_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  rw [h0] at h0'; cases h0'; rw [hN1] at hN1'; cases hN1'; rw [hN2] at hN2'; cases hN2'
  have hRD : UserSecurity.AccInTx n dex (serializeTx c metas signers ix df.percProgId) dex := ⟨0, by omega, .zero⟩
  have hRM : UserSecurity.AccInTx n dex (serializeTx c metas signers ix df.percProgId) mkt := ⟨1, by omega, .next .zero hN1⟩
  have hRP : UserSecurity.AccInTx n dex (serializeTx c metas signers ix df.percProgId) pfl := ⟨2, by omega, .next (.next .zero hN1) hN2⟩
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hVL1 := vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
  have hRel := hBodyK hVL1
  by_cases hHit : (metas[jp]'hjp).key = pKey
  · have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
    have hKM := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
    have ⟨hA, hMk, hBal, hOth⟩ := hBodyB hVL1 (by rw [hKM]; omega) (by rw [hKM]; omega)
    have hHdrP := hdr_of_kernelRel1 c metas signers ix df.percProgId sPost hB hjd hjm hjp hjp hndD hndM hndP hndP hDSz hMSz hPSz hRel
    have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 hjp hHit hndP hHdrP hRel.pflMeta.1
    have ⟨hActLeg, hMkLeg⟩ := chain_active_leg_of_svm df c metas signers ix hB hInv.2.2 hjm hjp hndM hndP hHit hSlLt hA hMk
    have hMSt : chainMktStatus c (metas[jm]'hjm).key = STATUS_ACTIVE ∨ chainMktStatus c (metas[jm]'hjm).key = STATUS_WINDDOWN := by
      unfold chainMktStatus; rw [chain_slot_u8_eq c metas signers ix df.percProgId hB hjm hndM MktOff.status (by rw [hMSz]; decide)]; exact hSt
    have hFw := commitTx_pfl_firewall_of_lock_balance df c metas signers ix sPost hB hInv.2.2 hjp hHit hndP hHdrP hSlLt hBal
    have hOthC := commitTx_pfl_otherLegs_eq_of_mem df c metas signers ix sPost hB hInv.2.2 hjp hHit hndP hHdrP hOth
    exact ⟨.refreshLeg (metas[jm]'hjm).key slotIdx.toNat, ⟨hSlLt, hActLeg, hMkLeg, hMSt, hFw, hOthC⟩, fun hCl => (hNotCl hCl).elim⟩
  · exact ev_of_noop (pKey_unch_of_kernelRel1_ne df c metas signers ix sPost hB hInv.2.2 hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz hHit hRel)

private theorem op11_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) ev ∧
      (ChainClosedPflOk df pKey (commitTx c metas signers sPost) → ev = .closedFlat) := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pflL, ownL, pflS, ownSRaw, ownS, _, _, hP6, hResDup, hSigL, hSigS, hPflNe,
    _, hDLen, _, hMOwn, hMLen, hMMag, _, hPLLen, _, _, hPSLen, _, _, _, _, hOwnL, hOwnS, hBody⟩ :=
    UserSecurity.compiled_op11_trade_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, _, _, _, _, _, _, _, hP6', hStFn⟩ :=
    compiled_op11_status_active_or_winddown (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  rw [hP6] at hP6'; cases hP6'
  obtain ⟨n, h0, hRD, hRM, hRPL, hROL, hRPS, hROSR⟩ := UserSecurity.parse6_reach hP6
  have ⟨ndD, ndM, ndPL, ndOL, ndPS⟩ : sPre.mem dex = ABI.nonDupMarker ∧ sPre.mem mkt = ABI.nonDupMarker ∧
      sPre.mem pflL = ABI.nonDupMarker ∧ sPre.mem ownL = ABI.nonDupMarker ∧ sPre.mem pflS = ABI.nonDupMarker := by
    unfold Program.handleTrade at hCall
    obtain ⟨_, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse6_ok_pure hp0; subst s0; rw [hP6] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := ChainLift.perc_requireNonDup_ok ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := ChainLift.perc_requireNonDup_ok ha2; subst a2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨d3, _⟩ := ChainLift.perc_requireNonDup_ok ha3; subst a3
    obtain ⟨_, a4, ha4, k0⟩ := bind_ok_elim k0; have ⟨d4, _⟩ := ChainLift.perc_requireNonDup_ok ha4; subst a4
    obtain ⟨_, _, ha5, _⟩ := bind_ok_elim k0; exact ⟨d1, d2, d3, d4, (ChainLift.perc_requireNonDup_ok ha5).1⟩
  have ⟨hROS, ndOS⟩ : UserSecurity.AccInTx n dex sPre ownS ∧ sPre.mem ownS = ABI.nonDupMarker := by
    rcases resolveDup_nonDup ndOL hResDup with ⟨rfl, hnd⟩ | rfl; exact ⟨hROSR, hnd⟩; exact ⟨hROL, ndOL⟩
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp1, hjp1, rfl, _, hndP1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPL
  obtain ⟨jp2, hjp2, rfl, _, hndP2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPS
  obtain ⟨jo1, hjo1, rfl, _, hndO1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hROL
  obtain ⟨jo2, hjo2, rfl, _, hndO2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hROS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP1 := hndP1Fn ndPL; have hndP2 := hndP2Fn ndPS; have hndO1 := hndO1Fn ndOL; have hndO2 := hndO2Fn ndOS
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hP1Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp1 hndP1 hPLLen
  have hP2Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp2 hndP2 hPSLen
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have hRewLe : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
    cases hC : c.accts (metas[jm]'hjm).key with
    | none => have hE : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hC]; rfl
              rw [hMSz] at hE; exact absurd hE (by decide)
    | some mA =>
      have hOr : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hC]
      have hOldSz : mA.data.size = MktOff.size.toNat := hOr ▸ hMSz
      have hMagM : byteArrayReadU32 mA.data 0 = MAGIC_MARKET := (slot_magic_read c metas signers ix df.percProgId hB hjm hndM hOr (by rw [hOldSz]; decide)).symm.trans hMMag
      have h64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
      rw [hOr, show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl] at h64; rw [h64]
      exact hInv.2.1 _ mA hC (by rw [← hOr, ← hIm.2.2.2.2.1]; exact (readPubkey_eq_of_user hMOwn).trans (parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0)) hOldSz hMagM
  have hRel := hBody (vl2_of_eq c metas signers ix df.percProgId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz (fun h => by subst h; exact hPflNe rfl)) hRewLe
  have hPDm := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have hMSt : chainMktStatus c (metas[jm]'hjm).key = STATUS_ACTIVE ∨ chainMktStatus c (metas[jm]'hjm).key = STATUS_WINDDOWN := by
    unfold chainMktStatus; rw [chain_slot_u8_eq c metas signers ix df.percProgId hB hjm hndM MktOff.status (by rw [hMSz]; decide)]
    exact hStFn (by rw [hPDm]; omega) (by rw [hPDm]; have : MktOff.size.toNat = 416 := rfl; omega)
  by_cases hHit1 : (metas[jp1]'hjp1).key = pKey
  · have hSigU := signer_of_pflOwner_slot df c metas signers ix hB hInv.2.2 hjp1 hjo1 hndP1 hndO1 hHit1 hSigL hOwnL
    have hHdr1 := hdr_of_kernelRel2 c metas signers ix df.percProgId sPost hB hjd hjm hjp1 hjp2 hjp1 hndD hndM hndP1 hndP2 hndP1 hDSz hMSz hP1Sz hP2Sz hRel
    have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 hjp1 hHit1 hndP1 hHdr1 hRel.pfl1Meta.1
    exact ⟨.signedTrade (metas[jm]'hjm).key, ⟨hSigU, hMSt⟩, fun hCl => (hNotCl hCl).elim⟩
  · by_cases hHit2 : (metas[jp2]'hjp2).key = pKey
    · have hSigU := signer_of_pflOwner_slot df c metas signers ix hB hInv.2.2 hjp2 hjo2 hndP2 hndO2 hHit2 hSigS hOwnS
      have hHdr2 := hdr_of_kernelRel2 c metas signers ix df.percProgId sPost hB hjd hjm hjp1 hjp2 hjp2 hndD hndM hndP1 hndP2 hndP2 hDSz hMSz hP1Sz hP2Sz hRel
      have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 hjp2 hHit2 hndP2 hHdr2 hRel.pfl2Meta.1
      exact ⟨.signedTrade (metas[jm]'hjm).key, ⟨hSigU, hMSt⟩, fun hCl => (hNotCl hCl).elim⟩
    · exact ev_of_noop (pKey_unch_of_kernelRel2_ne df c metas signers ix sPost hB hInv.2.2 hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz hHit1 hHit2 hRel)

private theorem accPtr_injective_b (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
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

private theorem accPtr_ne_of_idx_ne (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (_hI : SlotND c metas signers i hi) (_hJ : SlotND c metas signers j hj) :
    accPtr ACC_MEM_LO (txAccSpecs c metas signers) i ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) j :=
  fun hEq => hne (accPtr_injective_b c metas signers ix progId hB hi hj hEq)

private theorem op12_nonDup_slots {input : Ptr} {s s' : SvmState} (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl lt mint vp tp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok lt s ∧ AccountView.nextCursor lt s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vp s ∧ AccountView.nextCursor vp s = .ok tp s ∧
      s.mem mkt = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧ s.mem lt = ABI.nonDupMarker ∧ s.mem vp = ABI.nonDupMarker ∧ s.mem tp = ABI.nonDupMarker := by
  unfold Program.handleLiquidate at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨mkt, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h2; subst s2
  obtain ⟨pfl, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h3; subst s3
  obtain ⟨lt, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h4; subst s4
  obtain ⟨mint, s5, h5, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h5; subst s5
  obtain ⟨vp, s6, h6, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6
  obtain ⟨tp, s7, h7, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨d1, _⟩ := ChainLift.perc_requireNonDup_ok h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨d2, _⟩ := ChainLift.perc_requireNonDup_ok h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨d3, _⟩ := ChainLift.perc_requireNonDup_ok h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨d5, _⟩ := ChainLift.perc_requireNonDup_ok h13; subst s13
  obtain ⟨_, s14, h14, _⟩ := bind_ok_elim k; have ⟨d6, _⟩ := ChainLift.perc_requireNonDup_ok h14
  exact ⟨n, dex, mkt, pfl, lt, mint, vp, tp, ix, progId, h0, h2, h3, h4, h5, h6, h7, d1, d2, d3, d5, d6⟩

private theorem op12_m1_nextCursor_eq (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix) {jd jm' jp' jv' jlt' jt' jlp' : Nat}
    (hjd : jd < metas.length) (hjm' : jm' < metas.length) (hjp' : jp' < metas.length)
    (hjv' : jv' < metas.length) (hjlt' : jlt' < metas.length) (hjt' : jt' < metas.length)
    (hndD : SlotND c metas signers jd hjd) (hndM' : SlotND c metas signers jm' hjm') (hndP' : SlotND c metas signers jp' hjp')
    (hndV' : SlotND c metas signers jv' hjv') (hndLT' : SlotND c metas signers jlt' hjlt') (hndT' : SlotND c metas signers jt' hjt')
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz' : (c.acctOrEmpty (metas[jm']'hjm').key).data.size = MktOff.size.toNat)
    (hPSz' : (c.acctOrEmpty (metas[jp']'hjp').key).data.size = PflOff.size.toNat)
    {st : SvmState} {lpSt : AccountView}
    (hN7s : AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt') (serializeTx c metas signers ix df.percProgId) =
      .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp') (serializeTx c metas signers ix df.percProgId))
    (hMemSt : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) MktOff.size a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) UserSecurity.SPL_TOKEN_SIZE a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt')) UserSecurity.SPL_TOKEN_SIZE a →
      st.mem a = (serializeTx c metas signers ix df.percProgId).mem a)
    (hNcSt : AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt') st = .ok lpSt st) :
    lpSt = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp' := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hTInfo := slotInfo c metas signers ix df.percProgId hB hjt' hndT'
  have hHdrSt : ∀ a : UInt64, UserSecurity.inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt') 88 a → st.mem a = sPre.mem a := fun a ha => by
    have hTLo : ACC_MEM_LO.toNat ≤ a.toNat := by unfold UserSecurity.inSpan at ha; omega
    have hND_t : ∀ {k} (hk : k < metas.length), SlotND c metas signers k hk → ∀ (sz : UInt64),
        (sz.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size ∨ sz.toNat ≤ 10240) →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) sz a := fun {k} hk hK sz hsz hin => by
      by_cases htk : jt' = k
      · subst htk; have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt') (by omega)
        unfold UserSecurity.inSpan at ha hin; rw [hPD] at hin; have : (88 : UInt64).toNat = 88 := rfl; omega
      · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hjt' hk htk hndT' hK
        have hIk := slotInfo c metas signers ix df.percProgId hB hk hK
        have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
        unfold UserSecurity.inSpan at ha hin; rw [hPD] at hin; have : (88 : UInt64).toNat = 88 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        rcases hD with d | d <;> rcases hsz with hs | hs <;> omega
    exact hMemSt a hTLo (hND_t hjd hndD DexOff.size (Or.inl (Nat.le_of_eq hDSz.symm)))
      (hND_t hjm' hndM' MktOff.size (Or.inl (Nat.le_of_eq hMSz'.symm)))
      (hND_t hjp' hndP' PflOff.size (Or.inl (Nat.le_of_eq hPSz'.symm)))
      (hND_t hjv' hndV' UserSecurity.SPL_TOKEN_SIZE (Or.inr (by decide)))
      (hND_t hjlt' hndLT' UserSecurity.SPL_TOKEN_SIZE (Or.inr (by decide)))
  have hT88 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt').toNat + 88 < 2 ^ 64 := by omega
  have hM0 : st.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt') = sPre.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt') :=
    hHdrSt _ ⟨Nat.le_refl _, by have : (88 : UInt64).toNat = 88 := rfl; omega⟩
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt' + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt').toNat + 80 :=
    u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hDL := readU64_eq_of_memEqRange (s1 := st) (s2 := sPre) (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt' + ABI.accDataLenOffset)
    (by rw [h80]; omega)
    fun x hx => hHdrSt x (by unfold inSpan at hx; unfold UserSecurity.inSpan; rw [h80] at hx; have : (8 : UInt64).toNat = 8 := rfl; have : (88 : UInt64).toNat = 88 := rfl; omega)
  have h1 := (LeanSVM.Verify.nextCursor_ok_iff _ _ _ _).mp hNcSt
  have h2 := (LeanSVM.Verify.nextCursor_ok_iff _ _ _ _).mp hN7s
  rw [h1.2, h2.2, show st.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt') = sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt') from hM0, hDL]

private theorem op12_foreign_dex_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    {n : UInt64} {ixS : LeanSVM.ByteSlice} {progPtr : Ptr} {mLiqPfl : Option AccountView}
    {jd jm jp jlt jv : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length)
    (hjlt : jlt < metas.length) (hjv : jv < metas.length)
    (hndD : SlotND c metas signers jd hjd) (hndM : SlotND c metas signers jm hjm) (hndP : SlotND c metas signers jp hjp)
    (hndLT : SlotND c metas signers jlt hjlt) (hndV : SlotND c metas signers jv hjv)
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) =
      .ok (n, accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd, ixS, progPtr) (serializeTx c metas signers ix df.percProgId))
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat)
    (hDexEq : (metas[jd]'hjd).key ≠ df.dexKey)
    (hPflDex : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.dex) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)))
    (hLPInfo : ∀ lp, mLiqPfl = some lp →
      UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (serializeTx c metas signers ix df.percProgId) lp ∧
      (serializeTx c metas signers ix df.percProgId).mem lp = ABI.nonDupMarker ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (lp + ABI.accDataLenOffset) = PflOff.size ∧
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr lp + PflOff.dex) =
        LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)))
    (hNoCpiOrCpi :
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.size.toNat x →
        (∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∨
      (LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId ∧
       LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId ∧
       (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.size.toNat x →
        (∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) →
        ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x →
        ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt) 253 x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x))) :
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) ev ∧
      (ChainClosedPflOk df pKey (commitTx c metas signers sPost) → ev = .closedFlat) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hPflNeP := foreign_pfl_ne_pKey df c metas signers ix hB hAct hjd hjp hndD hndP hDexEq hPflDex
  refine ev_of_noop (noop_of_acctDataUnch hAct fun old hOld => by
    have ⟨hPSz0, hPOwn, _⟩ := pfl_sz_own hAct hOld
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey old hB hOld fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
      have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide)
      have hNeP : j ≠ jp := fun h => by subst h; exact hPflNeP hkj
      have hOwnPre : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by
        rw [(slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1, hOr, hPOwn]
      have hMem : ∀ (x : UInt64), (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
          x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
          sPost.mem x = sPre.mem x := fun x hx1 hx2 => by
        have hLo : ACC_MEM_LO.toNat ≤ x.toNat := Nat.le_trans (slotInfo c metas signers ix df.percProgId hB hj hnd).1 hx1
        have hND := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x hx1 hx2).1; rw [hDSz] at hND
        have hNM := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x hx1 hx2).1
        have hNP := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjp hNeP hnd hndP x hx1 hx2).1; rw [hPSz] at hNP
        have hNLP : ∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x := fun lp hlp => by
          have ⟨hRLP, ndLP, hLPLen, hLPDex⟩ := hLPInfo lp hlp
          obtain ⟨jlp, hjlp, rfl, _, hndLPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLP
          have hndLP := hndLPFn ndLP
          have hNeLP : j ≠ jlp := fun h => by subst h; exact foreign_pfl_ne_pKey df c metas signers ix hB hAct hjd hjlp hndD hndLP hDexEq hLPDex hkj
          have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlp hNeLP hnd hndLP x hx1 hx2).1
          rw [slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp hndLP hLPLen] at h; exact h
        rcases hNoCpiOrCpi with hNo | ⟨hVpO, hLTO, hCpiFr⟩
        · exact hNo x hLo hND (fun hin => hNM (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega)) hNP hNLP
        · have hNV : j ≠ jv := fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hVpO)
          have hNLT : j ≠ jlt := fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hLTO)
          exact hCpiFr x hLo hND (fun hin => hNM (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega)) hNP hNLP
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNV hnd hndV x hx1 hx2).2.2.1
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt hNLT hnd hndLT x hx1 hx2).2.2.1
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
      exact ⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hMem x (by omega) (by omega),
             fun x hx => let hb := hNB.1 x (Or.inr hx); hMem x (by omega) (by omega),
             fun x hx => let hb := hNB.2 x (by rw [hOr]; exact hx); hMem x (by omega) hb.2.2.1⟩
    exact ⟨a', hA', hO, hD⟩)

private theorem op12_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) ev ∧
      (ChainClosedPflOk df pKey (commitTx c metas signers sPost) → ev = .closedFlat) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨n, dex, mkt, pfl, liqTok, vaultPda, ixS, progPtr, mLiqPfl, h0,
    hRD, hRM, hRP, hRLT, hRV, ndD, ndM, ndP, ndLT, ndV,
    hDLen, hMLen, _, hPLen, _, hPflDex, hVpLink, hLPInfo, hM1Info, hSwap, hNoCpiOrCpi⟩ :=
    op12_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide)
      (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) (serializeTx_slotDisj c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  obtain ⟨jlt, hjlt, rfl, _, hndLTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have mkInfo := fun {j} hj hnd => slotInfo c metas signers ix df.percProgId hB (j := j) hj hnd
  have mkDisj := fun {i j} hi hj hne hI hJ x h1 h2 => slot_disj_other_nonDup c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hne hI hJ x h1 h2
  have mkBuf := fun {j} hj hnd sz h => serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB (j := j) hj hnd (sz := sz) h
  have mkHdrD := fun {i j} hi hj hI hJ {sz} h => slot_hdrDisj_any c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hI hJ (sz := sz) h
  have mkKeyD := fun {i j} hi hj hI hJ {sz} h => slot_keyDisj_any c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hI hJ (sz := sz) h
  have mkDataD := fun {i j} hi hj hne hI hJ {s1 s2} h1 h2 => slot_disj_data_pair c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hne hI hJ (li := s1) (lj := s2) h1 h2
  have mkHdrNF := fun {j k} hj hk hJ hK {x} hx off len hf => slot_hdr_not_in_field_span c metas signers ix df.percProgId hB (j := j) (k := k) hj hk hJ hK (x := x) hx off len hf
  have mkDataNF := fun {j k} hj hk hne hJ hK {x} hx off len hf => slot_data_not_in_other_field_span c metas signers ix df.percProgId hB (j := j) (k := k) hj hk hne hJ hK (x := x) hx off len hf
  have mkHdr0 := fun {j k} (hj : j < metas.length) (hk : k < metas.length) hJ hK {x} hx (len : UInt64) (hf : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) =>
    by have h := mkHdrNF hj hk hJ hK (x := x) hx 0 len (by simpa using hf); rwa [u64_add_0] at h
  have mkData0 := fun {j k} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k) hJ hK {x} hx (len : UInt64) (hf : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) =>
    by have h := mkDataNF hj hk hne hJ hK (x := x) hx 0 len (by simpa using hf); rwa [u64_add_0] at h
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · obtain ⟨_, hVSz, hVpNat0, hVpOwn32, hVpDel72⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv hndD hndV hDexEq hVpLink
    have hId := mkInfo hjd hndD
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72
      (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjd (fun h => by subst h; rw [hVSz] at hDSz; exact absurd hDSz (by decide)) hndV hndD)
      (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjm (fun h => by subst h; rw [hVSz] at hMSz; exact absurd hMSz (by decide)) hndV hndM)
      (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjp (fun h => by subst h; rw [hVSz] at hPSz; exact absurd hPSz (by decide)) hndV hndP)
    have hCpi0 := fun {α : Type} {m : SolanaM α} (hCfs : CpiFreeSpec (fun _ => False) 0 m) {v : α}
        (h : m { sPre with cpiHandler := ChainSplCpi.safeSplCpiHandler df.dexKey df.vaultPdaKey } = .ok v { sPre with cpiHandler := ChainSplCpi.safeSplCpiHandler df.dexKey df.vaultPdaKey }) => by
      have h1 := hCfs.1 defaultCpiHandler _ _ v h; rwa [with_cpi_default hRes.2.2.1] at h1
    obtain ⟨n', dex', mkt', pfl', lt', mint', vp', tp', ix', pid', mode, liqFeeE, hP0', hn7',
      hN1, hN2, hN3, hN4, hN5, hN6, hModeLe, hModeEq, _, _, _, _, hMLen', _, _, hPLen', _, _, _, _, hVpLink', _, hBody⟩ :=
      UserSecurity.compiled_op12_liquidate_spec_ext (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
    obtain ⟨_, _, _, _, _, _, _, _, _, _, slotIdx, liqFee, sClk', sRef',
      shortfall, rawClose, freeCap, legLock, legMm, posPnl, availCap, eq, markP, adlSide, closeEff, notional, maxFee,
      hP0b', hN1b', hN2b', hN3b', hN4b', hN5b', hN6b', hStAct, hSlotLt, hClk', hSettle', hFC', hLL', hLM', hPP', hAvN, hEqN, hUnh,
      hRcLe, hForm, hLeMax, hLeAv, hOfL⟩ :=
      compiled_op12_victim_and_takeover_bounded (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
    have hP0s := hCpi0 (cfs_parseIxOnly ACC_MEM_LO) hP0'; rw [h0] at hP0s; cases hP0s
    have hP0bs := hCpi0 (cfs_parseIxOnly ACC_MEM_LO) hP0b'; rw [h0] at hP0bs; cases hP0bs
    have hN1s := hCpi0 (cfs_nextCursor _) hN1; have hN2s := hCpi0 (cfs_nextCursor _) hN2; have hN3s := hCpi0 (cfs_nextCursor _) hN3
    have hN4s := hCpi0 (cfs_nextCursor _) hN4; have hN5s := hCpi0 (cfs_nextCursor _) hN5; have hN6s := hCpi0 (cfs_nextCursor _) hN6
    have hN1bs := hCpi0 (cfs_nextCursor _) hN1b'; rw [hN1s] at hN1bs; cases hN1bs
    have hN2bs := hCpi0 (cfs_nextCursor _) hN2b'; rw [hN2s] at hN2bs; cases hN2bs
    have hN3bs := hCpi0 (cfs_nextCursor _) hN3b'; rw [hN3s] at hN3bs; cases hN3bs
    have hN4bs := hCpi0 (cfs_nextCursor _) hN4b'; rw [hN4s] at hN4bs; cases hN4bs
    have hN5bs := hCpi0 (cfs_nextCursor _) hN5b'; rw [hN5s] at hN5bs; cases hN5bs
    have hN6bs := hCpi0 (cfs_nextCursor _) hN6b'; rw [hN6s] at hN6bs; cases hN6bs
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hP0c, hN1c, hN2c, hN3c, hN4c, hN5c, hN6c, ndM', ndP', ndLT', ndV', ndT'⟩ := op12_nonDup_slots hCall
    rw [h0] at hP0c; cases hP0c; rw [hN1s] at hN1c; cases hN1c; rw [hN2s] at hN2c; cases hN2c; rw [hN3s] at hN3c; cases hN3c
    rw [hN4s] at hN4c; cases hN4c; rw [hN5s] at hN5c; cases hN5c; rw [hN6s] at hN6c; cases hN6c
    have r1 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre 1 mkt' := .next .zero hN1s
    have r2 := UserSecurity.CursorReachableN.next r1 hN2s; have r3 := UserSecurity.CursorReachableN.next r2 hN3s
    have r5 := UserSecurity.CursorReachableN.next (.next r3 hN4s) hN5s; have r6 := UserSecurity.CursorReachableN.next r5 hN6s
    obtain ⟨jm', hjm', rfl, _, hndMFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨1, by omega, r1⟩
    obtain ⟨jp', hjp', rfl, _, hndPFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨2, by omega, r2⟩
    obtain ⟨jlt', hjlt', rfl, _, hndLTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨3, by omega, r3⟩
    obtain ⟨jv', hjv', rfl, _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨5, by omega, r5⟩
    obtain ⟨jt', hjt', rfl, _, hndTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨6, by omega, r6⟩
    have hndM' := hndMFn' ndM'; have hndP' := hndPFn' ndP'; have hndLT' := hndLTFn' ndLT'; have hndV' := hndVFn' ndV'; have hndT' := hndTFn' ndT'
    rw [readU64_with_cpi] at hMLen' hPLen'; simp only [user_readPubkey_with_cpi] at hVpLink'
    have hMSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm' hndM' hMLen'
    have hPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp' hndP' hPLen'
    obtain ⟨_, hVSz', _, _, _⟩ := vaultMeta_slot_info df c metas signers ix hB hInv.1 hjd hjv' hndD hndV' hDexEq (readPubkey_eq_of_user hVpLink')
    have hVL1 := vl1_of_eq c metas signers ix df.percProgId hB hjd hjm' hjp' hndD hndM' hndP' hDSz hMSz' hPSz'
    have hPosOf : liqFeeE ≠ 0 → liqFeeE > 0 := fun hf0 => UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hf0 (UInt64.toNat_inj.mp h))
    have mkH3 := fun {j} (hj : j < metas.length) hnd => And.intro (mkHdrD hj hjd hnd hndD (Nat.le_of_eq hDSz.symm)) (And.intro (mkHdrD hj hjm' hnd hndM' (Nat.le_of_eq hMSz'.symm)) (mkHdrD hj hjp' hnd hndP' (Nat.le_of_eq hPSz'.symm)))
    have ⟨hTokAcc, hBody2⟩ := hBody hVL1 (mkBuf hjt' hndT' 0 (Nat.zero_le _))
      (mkKeyD hjt' hjd hndT' hndD (Nat.le_of_eq hDSz.symm)) (mkKeyD hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm)) (mkKeyD hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
    have hLTSzOf : liqFeeE > 0 → (c.acctOrEmpty (metas[jlt']'hjlt').key).data.size = 165 := fun hPos => by
      have ⟨_, ⟨_, hLTSZ⟩⟩ := hTokAcc hPos (mkBuf hjv' hndV' 0 (Nat.zero_le _)) (mkBuf hjlt' hndLT' 0 (Nat.zero_le _))
        (mkH3 hjv' hndV').1 (mkH3 hjv' hndV').2.1 (mkH3 hjv' hndV').2.2 (mkH3 hjlt' hndLT').1 (mkH3 hjlt' hndLT').2.1 (mkH3 hjlt' hndLT').2.2
      rw [readU64_with_cpi] at hLTSZ; exact slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlt' hndLT' hLTSZ
    have hDNeV : jd ≠ jv' := fun h => by subst h; rw [hDSz] at hVSz'; exact absurd hVSz' (by decide)
    have hMNeV : jm' ≠ jv' := fun h => by subst h; rw [hMSz'] at hVSz'; exact absurd hVSz' (by decide)
    have hPNeV : jp' ≠ jv' := fun h => by subst h; rw [hPSz'] at hVSz'; exact absurd hVSz' (by decide)
    -- Unconditional `Op12TokDisj` from `serializeTx`'s `+10240` padding on every non-dup slot!
    have hPadDisj : ∀ {i j : Nat} (hi : i < metas.length) (hj : j < metas.length), i ≠ j →
        SlotND c metas signers i hi → SlotND c metas signers j hj →
        ∀ (li : UInt64), li.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size →
        UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) li
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) UserSecurity.SPL_TOKEN_SIZE := fun {i j} hi hj hne hI hJ li hli => by
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hi hj hne hI hJ
      have hIi := mkInfo hi hI; have hIj := mkInfo hj hJ
      have hPi := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
      have hPj := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      unfold UserSecurity.spansDisjoint; rw [hPi, hPj]
      have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have : UserSecurity.SPL_TOKEN_SIZE.toNat = 165 := rfl
      rcases hD with d | d
      · left; omega
      · right; omega
    have hHv := serializeTx_valid_input c metas signers ix df.percProgId hB.1 hB.2.1 hB.2.2
    have hMetas7 : 7 ≤ metas.length := by
      have hP := ValidSerializedInput.parseIxOnly_valid hHv; rw [hP] at h0; injection h0 with hT
      have hN : n = UInt64.ofNat (txAccSpecs c metas signers).length := (congrArg Prod.fst hT).symm
      rw [hN, txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.1; omega)] at hn7'; exact hn7'
    have hSlotEq : ∀ {k : Nat} (hk : k < metas.length) {j : Nat} (hj : j < metas.length),
        UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) →
        j = k := fun {k} hk {j} hj hr => by
      have hEq0 : jd = 0 := by
        have hP := ValidSerializedInput.parseIxOnly_valid hHv; rw [hP] at h0; injection h0 with hT
        exact accPtr_injective_b c metas signers ix df.percProgId hB hjd (by omega) (congrArg (fun t => t.2.1) hT).symm
      have hSt : ∀ {m : Nat} (hm : m < (txAccSpecs c metas signers).length) {a : AccountView},
          UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) sPre m a →
          a = accPtr ACC_MEM_LO (txAccSpecs c metas signers) m := fun {m} hm {a} hrm => by
        induction m generalizing a with
        | zero => cases hrm; rfl
        | succ m ih =>
          cases hrm with
          | next hr' hn' =>
            have hEqM := ih (Nat.lt_of_succ_lt hm) hr'; subst hEqM
            have hNc := hHv.nextCursor_at (Nat.lt_of_succ_lt hm)
            rw [hNc] at hn'; injection hn' with hVal; exact hVal.symm
      exact accPtr_injective_b c metas signers ix df.percProgId hB hj hk (hSt (by rw [txAccSpecs_length]; exact hk) (hEq0 ▸ hr))
    have hDNeLT : jd ≠ jlt' := by have h0' := hSlotEq (k := 0) (by omega) hjd .zero; have h3 := hSlotEq (k := 3) (by omega) hjlt' r3; omega
    have hMNeLT : jm' ≠ jlt' := by have h1 := hSlotEq (k := 1) (by omega) hjm' r1; have h3 := hSlotEq (k := 3) (by omega) hjlt' r3; omega
    have hPNeLT : jp' ≠ jlt' := by have h2 := hSlotEq (k := 2) (by omega) hjp' r2; have h3 := hSlotEq (k := 3) (by omega) hjlt' r3; omega
    have hOp12TokDisj : UserSecurity.Op12TokDisj (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm') (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt') :=
      ⟨mkBuf hjv' hndV' UserSecurity.SPL_TOKEN_SIZE (by rw [hVSz']; decide),
       ⟨(mkInfo hjlt' hndLT').1, by have := (mkInfo hjlt' hndLT').2.1; have : UserSecurity.SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩,
       hPadDisj hjd hjv' hDNeV hndD hndV' DexOff.size (Nat.le_of_eq hDSz.symm),
       hPadDisj hjd hjlt' hDNeLT hndD hndLT' DexOff.size (Nat.le_of_eq hDSz.symm),
       hPadDisj hjm' hjv' hMNeV hndM' hndV' MktOff.size (Nat.le_of_eq hMSz'.symm),
       hPadDisj hjm' hjlt' hMNeLT hndM' hndLT' MktOff.size (Nat.le_of_eq hMSz'.symm),
       hPadDisj hjp' hjv' hPNeV hndP' hndV' PflOff.size (Nat.le_of_eq hPSz'.symm),
       hPadDisj hjp' hjlt' hPNeLT hndP' hndLT' PflOff.size (Nat.le_of_eq hPSz'.symm)⟩
    have mkHV := fun {j} (hj : j < metas.length) hnd (hPos : liqFeeE > 0) => And.intro (mkHdrD hj hjv' hnd hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide)) (mkHdrD hj hjlt' hnd hndLT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hLTSzOf hPos]; decide))
    have hOp12 := hBody2 fun _ => hOp12TokDisj
    -- Build `CompiledLiqTriggerAndFee` + P1 firewall + other-7-legs once for victim `(metas[jp']'hjp').key = pKey`:
    have hVictimEvent : (metas[jp']'hjp').key = pKey →
        SlotHdr c metas signers ix df.percProgId sPost jp' →
        sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.magic) =
          sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.magic) →
        ((if ixS.len > 1 then sPre.readU8 (ixS.ptr + 1) else 0) = 1 →
          ∀ (st : SvmState) (liqPfl : AccountView),
            (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
              ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size a →
              ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) MktOff.size a →
              ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size a →
              ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) UserSecurity.SPL_TOKEN_SIZE a →
              ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt')) UserSecurity.SPL_TOKEN_SIZE a →
              st.mem a = sPre.mem a) →
            AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt') st = .ok liqPfl st →
            (AccountView.dataPtr liqPfl).toNat + PflOff.size.toNat < 2 ^ 64 ∧
            UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size (AccountView.dataPtr liqPfl) PflOff.size) →
        ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) ev ∧
          (ChainClosedPflOk df pKey (commitTx c metas signers sPost) → ev = .closedFlat) := fun hHitV hHdrP hPMagEq hM1D => by
      have hIm' := mkInfo hjm' hndM'; rw [hMSz'] at hIm'
      have hKM' := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm') (by omega)
      have ⟨hActS, hMkS, hMP', hAdl', hCl', hNt', hMF', hOfSpl⟩ := hOfL hVL1 (by rw [hKM']; omega) (by rw [hKM']; omega)
      have ⟨hBal, hOth, _⟩ := hOfSpl (safeSplLaw df.dexKey df.vaultPdaKey) (mkBuf hjt' hndT' 0 (Nat.zero_le _))
        (mkKeyD hjt' hjd hndT' hndD (Nat.le_of_eq hDSz.symm)) (mkKeyD hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
        (mkKeyD hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm)) hOp12TokDisj hM1D
      -- Strip `safeSplCpiHandler` from `readU8`/`readU64`/`readPubkey` BEFORE invoking chain-level lemmas (instant, zero `whnf`!)
      have hR8Cpi : ∀ p, ({ sPre with cpiHandler := ChainSplCpi.safeSplCpiHandler df.dexKey df.vaultPdaKey }).readU8 p = sPre.readU8 p := fun _ => rfl
      have hLPkCpi : ∀ p, LeanSVM.Verify.readPubkey { sPre with cpiHandler := ChainSplCpi.safeSplCpiHandler df.dexKey df.vaultPdaKey } p = LeanSVM.Verify.readPubkey sPre p :=
        fun _ => by unfold LeanSVM.Verify.readPubkey; simp only [readU64_with_cpi]
      rw [hR8Cpi] at hActS hStAct; rw [hLPkCpi, hLPkCpi] at hMkS
      have hBal0 : (sPost.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) slotIdx + LegOff.lockedMm)).toNat +
          (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.totalLockedMm)).toNat =
          (sPre.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) slotIdx + LegOff.lockedMm)).toNat +
          (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.totalLockedMm)).toNat := by
        simp only [readU64_with_cpi] at hBal; exact hBal
      -- Transfer CPI-free `getClockSlot` & `settleAndRefreshLeg` back to `defaultCpiHandler` (`sPre`)!
      let sClk0 : SvmState := { sClk' with cpiHandler := defaultCpiHandler }
      let sRef0 : SvmState := { sRef' with cpiHandler := defaultCpiHandler }
      have hClk0 : Program.getClockSlot sPre = .ok c.slot sClk0 := by
        have h1 := (cfs_getClockSlot (R := fun _ => False)).1 defaultCpiHandler _ _ _ hClk'
        rwa [with_cpi_default hRes.2.2.1, show sPre.slot = c.slot from hRes.2.2.2.1] at h1
      have hSettle0 : Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm'))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) slotIdx c.slot false true
          sClk0 = .ok shortfall sRef0 := by
        have h1 := (cfs_settleAndRefreshLeg_hl (R := fun _ => True) false true (Nat.le_of_lt hVL1.dHi)
          (by have := hVL1.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hVL1.pHi hSlotLt
          (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)).1 defaultCpiHandler _ _ _ hSettle'
        rwa [show sPre.slot = c.slot from hRes.2.2.2.1] at h1
      have hSlId : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
      have hR64Ref : ∀ p, sRef0.readU64 p = sRef'.readU64 p := fun _ => rfl
      have hR64Clk : ∀ p, sClk0.readU64 p = sClk'.readU64 p := fun _ => rfl
      have hR8Clk : ∀ p, sClk0.readU8 p = sClk'.readU8 p := fun _ => rfl
      have hTrig : CompiledLiqTriggerAndFee df (metas[jm']'hjm').key pKey slotIdx.toNat liqFee.toNat c :=
        ⟨metas, signers, ix, jd, jm', jp', sClk0, sRef0,
          shortfall, rawClose, freeCap, legLock, legMm, posPnl, availCap, eq, markP, adlSide, closeEff, notional, maxFee,
          hjd, hjm', hjp', hDexEq, rfl, hHitV, hClk0, by rw [hSlId]; exact hSettle0,
          by rw [hR64Ref]; exact hFC', by rw [hSlId, hR64Ref]; exact hLL', by rw [hSlId, hR64Ref]; exact hLM',
          by rw [hSlId, hR64Ref]; exact hPP', hAvN, hEqN, hUnh,
          by rw [hR64Ref]; exact hMP', by rw [hSlId, hR8Clk, hR64Ref]; exact hAdl', by rw [hSlId, hR64Clk]; exact hRcLe,
          hCl', hNt', by rw [hR64Ref]; exact hMF', hForm, hLeMax, hLeAv⟩
      have ⟨hActLeg, hMkLeg⟩ := chain_active_leg_of_svm df c metas signers ix hB hInv.2.2 hjm' hjp' hndM' hndP' hHitV hSlotLt hActS hMkS
      have hMSt : chainMktStatus c (metas[jm']'hjm').key = STATUS_ACTIVE := by
        unfold chainMktStatus; rw [chain_slot_u8_eq c metas signers ix df.percProgId hB hjm' hndM' MktOff.status (by rw [hMSz']; decide)]; exact hStAct
      have hFw := commitTx_pfl_firewall_of_lock_balance df c metas signers ix sPost hB hInv.2.2 hjp' hHitV hndP' hHdrP hSlotLt hBal0
      have hOthC := commitTx_pfl_otherLegs_eq_of_mem df c metas signers ix sPost hB hInv.2.2 hjp' hHitV hndP' hHdrP hOth
      have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 hjp' hHitV hndP' hHdrP hPMagEq
      exact ⟨.liquidation (metas[jm']'hjm').key slotIdx.toNat liqFee.toNat,
        ⟨hSlotLt, hActLeg, hMkLeg, hMSt, hTrig, hFw, hOthC⟩, fun hCl => (hNotCl hCl).elim⟩
    have hBuildHdr : ∀ (P_lp : UInt64 → Prop),
        (∀ x, UserSecurity.ACC_MEM_LO.toNat ≤ x.toNat → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size x →
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) MktOff.size x → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size x → P_lp x →
          (liqFeeE = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x)) → sPost.mem x = sPre.mem x) →
        (∀ j (hj : j < metas.length), SlotND c metas signers j hj → ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → P_lp x) →
        ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j :=
      fun P_lp hFr hLP_hdr j hj hnd =>
        have hStep := fun x hx => hFr x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
          (mkHdr0 hj hjd hnd hndD hx DexOff.size (Nat.le_of_eq hDSz.symm)) (mkHdr0 hj hjm' hnd hndM' hx MktOff.size (Nat.le_of_eq hMSz'.symm))
          (mkHdr0 hj hjp' hnd hndP' hx PflOff.size (Nat.le_of_eq hPSz'.symm)) (hLP_hdr j hj hnd x hx)
          (if hf0 : liqFeeE = 0 then Or.inl hf0 else Or.inr ⟨mkHdrNF hj hjv' hnd hndV' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide), mkHdrNF hj hjlt' hnd hndLT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf (hPosOf hf0)]; decide)⟩)
        ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    by_cases hm0 : mode = 0
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hPflMeta', hFrame', _⟩ := hOp12.1 hm0
      unfold UserSecurity.PflMetaEq at hPflMeta'; simp only [readU32_with_cpi, user_readPubkey_with_cpi] at hPflMeta' hFrame'
      have hHdrAll := hBuildHdr (fun _ => True) (fun x h1 h2 h3 h4 _ h5 => hFrame' x h1 h2 h3 h4 h5) (fun _ _ _ _ _ => trivial)
      by_cases hHit : (metas[jp']'hjp').key = pKey
      · exact hVictimEvent hHit (hHdrAll jp' hjp' hndP') hPflMeta'.1 fun hm1 => by
          rw [readU8_with_cpi] at hModeEq; rw [← hModeEq, hm0] at hm1; exact absurd hm1 (by decide)
      · refine ev_of_noop (noop_of_acctDataUnch hInv.2.2 (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
          (Mut := fun j => j = jd ∨ j = jm' ∨ j = jp' ∨ (liqFeeE ≠ 0 ∧ (j = jv' ∨ j = jlt'))) (fun j hj hnd hNot => ?_) pKey fun old hOld j hj hkj _ hMut => ?_))
        · exact ⟨hHdrAll j hj hnd, fun x hx => hFrame' x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
            (mkData0 hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.size (Nat.le_of_eq hDSz.symm))
            (mkData0 hj hjm' (fun h => hNot (Or.inr (Or.inl h))) hnd hndM' hx MktOff.size (Nat.le_of_eq hMSz'.symm))
            (mkData0 hj hjp' (fun h => hNot (Or.inr (Or.inr (Or.inl h)))) hnd hndP' hx PflOff.size (Nat.le_of_eq hPSz'.symm))
            (if hf0 : liqFeeE = 0 then Or.inl hf0 else Or.inr ⟨mkDataNF hj hjv' (fun h => hNot (Or.inr (Or.inr (Or.inr ⟨hf0, Or.inl h⟩)))) hnd hndV' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide),
              mkDataNF hj hjlt' (fun h => hNot (Or.inr (Or.inr (Or.inr ⟨hf0, Or.inr h⟩)))) hnd hndLT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf (hPosOf hf0)]; decide)⟩)⟩
        · have hPSz0 := (pfl_sz_own hInv.2.2 hOld).1; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
          rcases hMut with rfl | rfl | rfl | ⟨hf0, rfl | rfl⟩
          · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
          · rw [hOr, hPSz0] at hMSz'; exact absurd hMSz' (by decide)
          · exact hHit hkj
          · rw [hOr, hPSz0] at hVSz'; exact absurd hVSz' (by decide)
          · have hL := hLTSzOf (hPosOf hf0); rw [hOr, hPSz0] at hL; exact absurd hL (by decide)
    · have hM1 : mode = 1 := UInt8.toNat_inj.mp (by have hne : mode.toNat ≠ 0 := fun h => hm0 (UInt8.toNat_inj.mp h); have : (1 : UInt8).toNat = 1 := rfl; omega)
      obtain ⟨hn9, liqPfl, liqOwner, hN7, hLpHdrFn, hM1Post⟩ := hOp12.2 hM1 (mkH3 hjt' hndT').1 (mkH3 hjt' hndT').2.1 (mkH3 hjt' hndT').2.2 (mkHV hjt' hndT')
      have hN7s := hCpi0 (cfs_nextCursor _) hN7; have r7 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre 7 liqPfl := .next r6 hN7s
      obtain ⟨lp0, lo0, _, r7_0, hN8_0, ndLP0, ndLO0⟩ := hM1Info (by rw [readU8_with_cpi] at hModeEq; exact hModeEq.symm.trans hM1)
      have hLpEq0 : liqPfl = lp0 := cursorReachableN_det r7 r7_0
      obtain ⟨jlp', hjlp', rfl, _, hndLPFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨7, by omega, r7⟩; have hndLP' := hndLPFn' (hLpEq0 ▸ ndLP0)
      have hPidInfo := parseIxOnly_progPtr_info c metas signers ix df.percProgId hB h0; have hIp' := mkInfo hjp' hndP'
      have hKeyOrPidSafe : ∀ a : UInt64, (UserSecurity.inSpan progPtr 32 a ∨ UserSecurity.inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) 32 a ∨
          UserSecurity.inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) 32 a) →
          UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size a ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) MktOff.size a ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size a ∧
          (liqFeeE = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) UserSecurity.SPL_TOKEN_SIZE a ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt')) UserSecurity.SPL_TOKEN_SIZE a)) := fun a hA => by
        have hLoA : UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat := by
          have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
          rcases hA with h1 | h2 | h3
          · unfold UserSecurity.inSpan at h1; omega
          · have hK := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by omega); unfold UserSecurity.inSpan at h2; rw [hK] at h2; omega
          · have hK := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega); unfold UserSecurity.inSpan at h3; rw [hK] at h3; omega
        have hOne : ∀ {k} (hk : k < metas.length), SlotND c metas signers k hk → ∀ {sz : UInt64}, sz.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) sz a := fun {k} hk hK {sz} hSz hin => by
          rcases hA with h1 | h2 | h3
          · have hIk := mkInfo hk hK; have hDP := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega); have hPl := hPidInfo.2.2 k hk hK; unfold UserSecurity.inSpan at h1 hin; rw [hDP] at hin; omega
          · have hD := mkKeyD hjd hk hndD hK hSz; unfold UserSecurity.spansDisjoint at hD; unfold UserSecurity.inSpan at h2 hin; omega
          · have hD := mkKeyD hjp' hk hndP' hK hSz; unfold UserSecurity.spansDisjoint at hD; unfold UserSecurity.inSpan at h3 hin; omega
        exact ⟨hLoA, hOne hjd hndD (Nat.le_of_eq hDSz.symm), hOne hjm' hndM' (Nat.le_of_eq hMSz'.symm), hOne hjp' hndP' (Nat.le_of_eq hPSz'.symm),
          if hf0 : liqFeeE = 0 then Or.inl hf0 else Or.inr ⟨hOne hjv' hndV' (Nat.le_of_eq hVSz'.symm), hOne hjlt' hndLT' (Nat.le_of_eq (hLTSzOf (hPosOf hf0)).symm)⟩⟩
      have hKP_p : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')).toNat + 32 < 2 ^ 64 := by rw [ChainLift.keyPtr_toNat (by omega)]; omega
      have hKP_d : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + 32 < 2 ^ 64 := by rw [ChainLift.keyPtr_toNat (by omega)]; omega
      have ⟨hN8', hLpNeP_k, _, hLPLen'⟩ := hLpHdrFn (mkBuf hjlp' hndLP' 0 (Nat.zero_le _)) (mkH3 hjlp' hndLP').1 (mkH3 hjlp' hndLP').2.1 (mkH3 hjlp' hndLP').2.2 (mkHV hjlp' hndLP') hPidInfo.2.1 hKP_p (fun a hA => hKeyOrPidSafe a (hA.elim Or.inl (fun h => Or.inr (Or.inr h))))
      rw [readU64_with_cpi] at hLPLen'; have hLPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp' hndLP' hLPLen'; have hN8s := hCpi0 (cfs_nextCursor _) hN8'
      have hLoEq0 : liqOwner = lo0 := by rw [← hLpEq0] at hN8_0; rw [hN8s] at hN8_0; cases hN8_0; rfl
      obtain ⟨jlo', hjlo', rfl, _, hndLOFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨8, by omega, .next r7 hN8s⟩; have hndLO' := hndLOFn' (hLoEq0 ▸ ndLO0)
      obtain ⟨_, hLoSig', _, _, _, _, _, hLoOwn', _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPflMeta', hLiqPflMeta', hFrame', _⟩ := hM1Post
        (mkBuf hjlp' hndLP' PflOff.size (by rw [hLPSz']; decide)) (mkH3 hjlp' hndLP').1 (mkH3 hjlp' hndLP').2.1 (mkH3 hjlp' hndLP').2.2
        (mkDataD hjlp' hjd (fun h => by subst h; rw [hLPSz'] at hDSz; exact absurd hDSz (by decide)) hndLP' hndD (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hDSz.symm))
        (mkDataD hjlp' hjm' (fun h => by subst h; rw [hLPSz'] at hMSz'; exact absurd hMSz' (by decide)) hndLP' hndM' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hMSz'.symm))
        (mkDataD hjlp' hjp' (fun h => by subst h; exact hLpNeP_k rfl) hndLP' hndP' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hPSz'.symm))
        (mkBuf hjlo' hndLO' 0 (Nat.zero_le _)) (mkH3 hjlo' hndLO').1 (mkH3 hjlo' hndLO').2.1 (mkH3 hjlo' hndLO').2.2
        (fun hPos => ⟨(mkHV hjlp' hndLP' hPos).1, (mkHV hjlp' hndLP' hPos).2,
          mkDataD hjlp' hjv' (fun h => by subst h; rw [hLPSz'] at hVSz'; exact absurd hVSz' (by decide)) hndLP' hndV' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hVSz'.symm),
          mkDataD hjlp' hjlt' (fun h => by subst h; have hL := hLTSzOf hPos; rw [hLPSz'] at hL; exact absurd hL (by decide)) hndLP' hndLT' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq (hLTSzOf hPos).symm),
          (mkHV hjlo' hndLO' hPos).1, (mkHV hjlo' hndLO' hPos).2⟩) hPidInfo.2.1 hKP_d hKP_p hKeyOrPidSafe
      unfold UserSecurity.PflMetaEq at hPflMeta' hLiqPflMeta'; simp only [readU32_with_cpi, user_readPubkey_with_cpi] at hLoOwn' hPflMeta' hLiqPflMeta' hFrame'
      have hHdrAll := hBuildHdr (fun x => ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp')) PflOff.size x) hFrame'
        (fun j hj hnd x hx => mkHdr0 hj hjlp' hnd hndLP' hx PflOff.size (Nat.le_of_eq hLPSz'.symm))
      by_cases hHitV : (metas[jp']'hjp').key = pKey
      · exact hVictimEvent hHitV (hHdrAll jp' hjp' hndP') hPflMeta'.1 fun _ st lpSt hMemSt hNcSt => by
          have hLpSame := op12_m1_nextCursor_eq df c metas signers ix hB hjd hjm' hjp' hjv' hjlt' hjt' hndD hndM' hndP' hndV' hndLT' hndT' hDSz hMSz' hPSz' hN7s hMemSt hNcSt
          subst hLpSame
          have hIlp := mkInfo hjlp' hndLP'; rw [hLPSz'] at hIlp
          have hPDlp := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp') (by omega)
          exact ⟨by rw [hPDlp]; have : PflOff.size.toNat = 976 := rfl; omega,
            mkDataD hjp' hjlp' (fun h => by subst h; exact hLpNeP_k rfl) hndP' hndLP' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hLPSz'.symm)⟩
      · by_cases hHitL : (metas[jlp']'hjlp').key = pKey
        · have hSigU := signer_of_pflOwner_slot df c metas signers ix hB hInv.2.2 hjlp' hjlo' hndLP' hndLO' hHitL hLoSig' hLoOwn'
          have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 hjlp' hHitL hndLP' (hHdrAll jlp' hjlp' hndLP') hLiqPflMeta'.1
          have hMSt : chainMktStatus c (metas[jm']'hjm').key = STATUS_ACTIVE := by
            unfold chainMktStatus; rw [chain_slot_u8_eq c metas signers ix df.percProgId hB hjm' hndM' MktOff.status (by rw [hMSz']; decide)]; rw [readU8_with_cpi] at hStAct; exact hStAct
          exact ⟨.signedTrade (metas[jm']'hjm').key, ⟨hSigU, Or.inl hMSt⟩, fun hCl => (hNotCl hCl).elim⟩
        · refine ev_of_noop (noop_of_acctDataUnch hInv.2.2 (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
            (Mut := fun j => j = jd ∨ j = jm' ∨ j = jp' ∨ j = jlp' ∨ (liqFeeE ≠ 0 ∧ (j = jv' ∨ j = jlt'))) (fun j hj hnd hNot => ?_) pKey fun old hOld j hj hkj _ hMut => ?_))
          · exact ⟨hHdrAll j hj hnd, fun x hx => hFrame' x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
              (mkData0 hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.size (Nat.le_of_eq hDSz.symm))
              (mkData0 hj hjm' (fun h => hNot (Or.inr (Or.inl h))) hnd hndM' hx MktOff.size (Nat.le_of_eq hMSz'.symm))
              (mkData0 hj hjp' (fun h => hNot (Or.inr (Or.inr (Or.inl h)))) hnd hndP' hx PflOff.size (Nat.le_of_eq hPSz'.symm))
              (mkData0 hj hjlp' (fun h => hNot (Or.inr (Or.inr (Or.inr (Or.inl h))))) hnd hndLP' hx PflOff.size (Nat.le_of_eq hLPSz'.symm))
              (if hf0 : liqFeeE = 0 then Or.inl hf0 else Or.inr ⟨mkDataNF hj hjv' (fun h => hNot (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf0, Or.inl h⟩))))) hnd hndV' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide),
                mkDataNF hj hjlt' (fun h => hNot (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf0, Or.inr h⟩))))) hnd hndLT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf (hPosOf hf0)]; decide)⟩)⟩
          · have hPSz0 := (pfl_sz_own hInv.2.2 hOld).1; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
            rcases hMut with rfl | rfl | rfl | rfl | ⟨hf0, rfl | rfl⟩
            · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
            · rw [hOr, hPSz0] at hMSz'; exact absurd hMSz' (by decide)
            · exact hHitV hkj
            · exact hHitL hkj
            · rw [hOr, hPSz0] at hVSz'; exact absurd hVSz' (by decide)
            · have hL := hLTSzOf (hPosOf hf0); rw [hOr, hPSz0] at hL; exact absurd hL (by decide)
  · exact op12_foreign_dex_ev df c metas signers ix sPost hB hInv.2.2 hjd hjm hjp hjlt hjv hndD hndM hndP hndLT hndV h0 hDSz hMSz hPSz hDexEq hPflDex hLPInfo
      (hNoCpiOrCpi.imp id fun ⟨h1, h2, _, _, _, h6, _⟩ => ⟨h1, h2, h6⟩)

private theorem op13_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) ev ∧
      (ChainClosedPflOk df pKey (commitTx c metas signers sPost) → ev = .closedFlat) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pfl, _, _, hP3, _, hDLen, _, _, hMLen, _, _, hPLen, _, _, _, hBodyK⟩ :=
    UserSecurity.compiled_op13_clearDeadLeg_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, _, _, _, _, slotIdx, hP3', hSt, hSlLt, hBodyB⟩ :=
    compiled_op13_bounded_clearDeadLeg (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  rw [hP3] at hP3'; cases hP3'
  obtain ⟨_, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hVL1 := vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
  have hRel := hBodyK hVL1
  by_cases hHit : (metas[jp]'hjp).key = pKey
  · have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
    have hKM := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
    have ⟨hA, hMk, hOiL0, hOiS0, hBal, hOth⟩ := hBodyB hVL1 (by rw [hKM]; omega) (by rw [hKM]; omega)
    have hHdrP := hdr_of_kernelRel1 c metas signers ix df.percProgId sPost hB hjd hjm hjp hjp hndD hndM hndP hndP hDSz hMSz hPSz hRel
    have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 hjp hHit hndP hHdrP hRel.pflMeta.1
    have ⟨hActLeg, hMkLeg⟩ := chain_active_leg_of_svm df c metas signers ix hB hInv.2.2 hjm hjp hndM hndP hHit hSlLt hA hMk
    have hMSt : chainMktStatus c (metas[jm]'hjm).key = STATUS_ACTIVE ∨ chainMktStatus c (metas[jm]'hjm).key = STATUS_WINDDOWN := by
      unfold chainMktStatus; rw [chain_slot_u8_eq c metas signers ix df.percProgId hB hjm hndM MktOff.status (by rw [hMSz]; decide)]; exact hSt
    have hSideEq : chainPflLegSide c pKey slotIdx.toNat =
        (serializeTx c metas signers ix df.percProgId).readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) slotIdx + LegOff.side) :=
      chain_pfl_leg_u8_eq df c metas signers ix hB hInv.2.2 hjp hndP hHit hSlLt (by decide)
    have hOiLEq : chainMktOiLong c (metas[jm]'hjm).key =
        ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.oiLong)).toNat := by
      unfold chainMktOiLong; rw [chain_slot_u64_eq c metas signers ix df.percProgId hB hjm hndM MktOff.oiLong (by rw [hMSz]; decide)]
    have hOiSEq : chainMktOiShort c (metas[jm]'hjm).key =
        ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.oiShort)).toNat := by
      unfold chainMktOiShort; rw [chain_slot_u64_eq c metas signers ix df.percProgId hB hjm hndM MktOff.oiShort (by rw [hMSz]; decide)]
    have hFw := commitTx_pfl_firewall_of_lock_balance df c metas signers ix sPost hB hInv.2.2 hjp hHit hndP hHdrP hSlLt hBal
    have hOthC := commitTx_pfl_otherLegs_eq_of_mem df c metas signers ix sPost hB hInv.2.2 hjp hHit hndP hHdrP hOth
    exact ⟨.clearDeadLeg (metas[jm]'hjm).key slotIdx.toNat,
      ⟨hSlLt, hActLeg, hMkLeg, hMSt,
       fun hs => by rw [hOiLEq, hOiL0 (hSideEq.symm.trans hs)]; rfl,
       fun hs => by rw [hOiSEq, hOiS0 (fun h => hs (hSideEq.trans h))]; rfl,
       hFw, hOthC⟩, fun hCl => (hNotCl hCl).elim⟩
  · exact ev_of_noop (pKey_unch_of_kernelRel1_ne df c metas signers ix sPost hB hInv.2.2 hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz hHit hRel)

private theorem op14_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, hBody⟩ := UserSecurity.compiled_op14_startWindDown_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn (parseStrict2_nonDup hP2).1
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨_, _, _, _, _, _, _, _, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have h416 : MktOff.size.toNat = 416 := rfl
  exact pKey_unch_of_mkt_only df c metas signers ix sPost hB hAct hjm hndM hMSz fun x hLo hNotM =>
    hFrame x hLo
      (fun hEq => hNotM (by subst hEq; unfold UserSecurity.inSpan; rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega)]; have : MktOff.status.toNat = 4 := rfl; omega))
      (fun hIn => hNotM (by unfold UserSecurity.inSpan at hIn ⊢; rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.windDownSlot.toNat = 128 := rfl; omega)] at hIn; have : MktOff.windDownSlot.toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))

private theorem op15_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleForceClosePair ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) ev ∧
      (ChainClosedPflOk df pKey (commitTx c metas signers sPost) → ev = .closedFlat) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pflL, pflS, _, _, hP4, hPflNe, _, hDLen, _, _, hMLen, _, _, hPLLen, _, _, hPSLen, _, _, _, _, hBodyK⟩ :=
    UserSecurity.compiled_op15_forceClosePair_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, _, _, _, _, _, slotL, slotS, hP4', hStWd, hLLt, hSLt, hBodyB⟩ :=
    compiled_op15_bounded_forceClosePair (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  rw [hP4] at hP4'; cases hP4'
  obtain ⟨_, h0, hRD, hRM, hRPL, hRPS⟩ := UserSecurity.parseStrict4_reach hP4; have ⟨ndD, ndM, ndPL, ndPS⟩ := parseStrict4_nonDup hP4
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp1, hjp1, rfl, _, hndP1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPL
  obtain ⟨jp2, hjp2, rfl, _, hndP2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP1 := hndP1Fn ndPL; have hndP2 := hndP2Fn ndPS
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hP1Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp1 hndP1 hPLLen
  have hP2Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp2 hndP2 hPSLen
  have hVL2 := vl2_of_eq c metas signers ix df.percProgId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz (fun h => by subst h; exact hPflNe rfl)
  have hRel := hBodyK hVL2
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have hKM := ChainLift.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have ⟨hWdWin, hActL, hMkL, hActS, hMkS, hBalL, hOthL, hBalS, hOthS⟩ := hBodyB hVL2 (by rw [hKM]; omega) (by rw [hKM]; omega)
  have hMSt : chainMktStatus c (metas[jm]'hjm).key = STATUS_WINDDOWN := by
    unfold chainMktStatus; rw [chain_slot_u8_eq c metas signers ix df.percProgId hB hjm hndM MktOff.status (by rw [hMSz]; decide)]; exact hStWd
  have hMWd : chainMktWindDownSlot c (metas[jm]'hjm).key + chainMktExitWindow c (metas[jm]'hjm).key ≤ c.slot.toNat := by
    unfold chainMktWindDownSlot chainMktExitWindow
    rw [chain_slot_u64_eq c metas signers ix df.percProgId hB hjm hndM MktOff.windDownSlot (by rw [hMSz]; decide),
        chain_slot_u64_eq c metas signers ix df.percProgId hB hjm hndM MktOff.exitWindow (by rw [hMSz]; decide)]
    exact hWdWin
  by_cases hHit1 : (metas[jp1]'hjp1).key = pKey
  · have hHdr1 := hdr_of_kernelRel2 c metas signers ix df.percProgId sPost hB hjd hjm hjp1 hjp2 hjp1 hndD hndM hndP1 hndP2 hndP1 hDSz hMSz hP1Sz hP2Sz hRel
    have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 hjp1 hHit1 hndP1 hHdr1 hRel.pfl1Meta.1
    have ⟨hAL, hML⟩ := chain_active_leg_of_svm df c metas signers ix hB hInv.2.2 hjm hjp1 hndM hndP1 hHit1 hLLt hActL hMkL
    exact ⟨.forceClosePair (metas[jm]'hjm).key slotL.toNat,
      ⟨hLLt, hAL, hML, hMSt, hMWd,
       commitTx_pfl_firewall_of_lock_balance df c metas signers ix sPost hB hInv.2.2 hjp1 hHit1 hndP1 hHdr1 hLLt hBalL,
       commitTx_pfl_otherLegs_eq_of_mem df c metas signers ix sPost hB hInv.2.2 hjp1 hHit1 hndP1 hHdr1 hOthL⟩,
      fun hCl => (hNotCl hCl).elim⟩
  · by_cases hHit2 : (metas[jp2]'hjp2).key = pKey
    · have hHdr2 := hdr_of_kernelRel2 c metas signers ix df.percProgId sPost hB hjd hjm hjp1 hjp2 hjp2 hndD hndM hndP1 hndP2 hndP2 hDSz hMSz hP1Sz hP2Sz hRel
      have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 hjp2 hHit2 hndP2 hHdr2 hRel.pfl2Meta.1
      have ⟨hAS, hMS⟩ := chain_active_leg_of_svm df c metas signers ix hB hInv.2.2 hjm hjp2 hndM hndP2 hHit2 hSLt hActS hMkS
      exact ⟨.forceClosePair (metas[jm]'hjm).key slotS.toNat,
        ⟨hSLt, hAS, hMS, hMSt, hMWd,
         commitTx_pfl_firewall_of_lock_balance df c metas signers ix sPost hB hInv.2.2 hjp2 hHit2 hndP2 hHdr2 hSLt hBalS,
         commitTx_pfl_otherLegs_eq_of_mem df c metas signers ix sPost hB hInv.2.2 hjp2 hHit2 hndP2 hHdr2 hOthS⟩,
        fun hCl => (hNotCl hCl).elim⟩
    · exact ev_of_noop (pKey_unch_of_kernelRel2_ne df c metas signers ix sPost hB hInv.2.2 hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz hHit1 hHit2 hRel)

private theorem op16_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  obtain ⟨dex, mkt, _, _, hP2, _, hDLen, _, _, hMLen, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op16_resolveMarket_spec_ext hCall
  obtain ⟨_, h0, _, hRD, hRM⟩ := UserSecurity.parseStrict2_reach hP2; have ⟨ndD, ndM⟩ := parseStrict2_nonDup hP2
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndD := hndDFn ndD; have hndM := hndMFn ndM
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hDNeM : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hFrame, _⟩ :=
    hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd hndD (sz := DexOff.size) (by rw [hDSz]; decide))
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
      (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjm hDNeM hndD hndM (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm))
  exact noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
    (Mut := fun j => j = jd ∨ j = jm) (fun j hj hnd hNot =>
      ⟨⟨fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inl hx)).1
          (hdr_not_data c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inl hx) DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inl hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _)),
        fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inr hx)).1
          (hdr_not_data c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inr hx) DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
          (hdr_not_data c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inr hx) MktOff.size (by rw [hMSz]; exact Nat.le_refl _))⟩,
       fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
          (data_not_other_data c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
          (data_not_other_data c metas signers ix df.percProgId hB hj hjm (fun h => hNot (Or.inr h)) hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))⟩)
    pKey fun old hOld j hj hkj _ hMut => by
      have hPSz0 := (pfl_sz_own hAct hOld).1; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      rcases hMut with rfl | rfl
      · rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
      · rw [hOr, hPSz0] at hMSz; exact absurd hMSz (by decide))

private theorem op17_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleClaimResolved ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) ev ∧
      (ChainClosedPflOk df pKey (commitTx c metas signers sPost) → ev = .closedFlat) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pfl, _, _, hP3, _, hDLen, _, _, hMLen, _, _, hPLen, _, _, _, _, hBodyK⟩ :=
    UserSecurity.compiled_op17_claimResolved_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, _, _, _, _, slotIdx, pay, hP3', hStRes, hSlLt, hActS, hMkS, hPayEq, hBodyB⟩ :=
    compiled_op17_bounded_claimResolved (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  rw [hP3] at hP3'; cases hP3'
  obtain ⟨_, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hVL1 := vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
  have hRel := hBodyK hVL1
  by_cases hHit : (metas[jp]'hjp).key = pKey
  · have ⟨hCapAdd, _, hOth⟩ := hBodyB hVL1
    have hHdrP := hdr_of_kernelRel1 c metas signers ix df.percProgId sPost hB hjd hjm hjp hjp hndD hndM hndP hndP hDSz hMSz hPSz hRel
    have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 hjp hHit hndP hHdrP hRel.pflMeta.1
    rcases commitTx_accts_cases c metas signers sPost pKey with hRO | ⟨j', hj', hkj', hWrt', hnd', _⟩
    · exact ev_of_noop (noop_of_ro hInv.2.2 hRO)
    · have hjj : j' = jp := if h : j' = jp then h else absurd (hkj'.trans hHit.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hjp h hnd' hndP)
      subst j'
      obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hInv.2.2
      have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hHit, hPEq]
      obtain ⟨pA', hPA', _, _, _, _, _, _, hR64, _⟩ :=
        commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPEq jp hjp hHit hndP hWrt' hHdrP.1 hHdrP.2
      have ⟨hActLeg, hMkLeg⟩ := chain_active_leg_of_svm df c metas signers ix hB hInv.2.2 hjm hjp hndM hndP hHit hSlLt hActS hMkS
      have hMSt : chainMktStatus c (metas[jm]'hjm).key = STATUS_RESOLVED := by
        unfold chainMktStatus; rw [chain_slot_u8_eq c metas signers ix df.percProgId hB hjm hndM MktOff.status (by rw [hMSz]; decide)]; exact hStRes
      have hResNum : chainMktResolvedNum c (metas[jm]'hjm).key =
          ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.resolvedNum)).toNat := by
        unfold chainMktResolvedNum; rw [chain_slot_u64_eq c metas signers ix df.percProgId hB hjm hndM MktOff.resolvedNum (by rw [hMSz]; decide)]
      have hResDen : chainMktResolvedDen c (metas[jm]'hjm).key =
          ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.resolvedDen)).toNat := by
        unfold chainMktResolvedDen; rw [chain_slot_u64_eq c metas signers ix df.percProgId hB hjm hndM MktOff.resolvedDen (by rw [hMSz]; decide)]
      have hPosPnl : chainPflLegPosPnl c pKey slotIdx.toNat =
          ((serializeTx c metas signers ix df.percProgId).readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) slotIdx + LegOff.posPnl)).toNat := by
        unfold chainPflLegPosPnl; simp only [hActLeg, ↓reduceIte]
        rw [chain_pfl_leg_u64_eq df c metas signers ix hB hInv.2.2 hjp hndP hHit hSlLt (off := LegOff.posPnl) (by decide)]
      have hCapPre : chainPflTotalCap c pKey = UserSecurity.pflCap (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) := by
        have hC := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp hndP PflOff.capital.toNat (by rw [hOr, hPSz0]; decide)
        have hL := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp hndP PflOff.totalLockedMm.toNat (by rw [hOr, hPSz0]; decide)
        rw [hOr, show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl] at hC
        rw [hOr, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl] at hL
        unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked UserSecurity.pflCap Chain.acctOrEmpty; rw [hPEq, hC, hL]
      have hCapPost : chainPflTotalCap (commitTx c metas signers sPost) pKey = UserSecurity.pflCap sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) := by
        unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked UserSecurity.pflCap Chain.acctOrEmpty
        rw [hPA', hR64 PflOff.capital.toNat (by rw [hPSz0]; decide), hR64 PflOff.totalLockedMm.toNat (by rw [hPSz0]; decide),
            show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl]
      exact ⟨.claimResolved (metas[jm]'hjm).key slotIdx.toNat pay.toNat,
        ⟨hSlLt, hActLeg, hMkLeg, hMSt, by rw [hResDen, hResNum, hPosPnl]; exact hPayEq,
         by rw [hCapPost, hCapAdd, ← hCapPre],
         commitTx_pfl_otherLegs_eq_of_mem df c metas signers ix sPost hB hInv.2.2 hjp hHit hndP hHdrP hOth⟩,
        fun hCl => (hNotCl hCl).elim⟩
  · exact ev_of_noop (pKey_unch_of_kernelRel1_ne df c metas signers ix sPost hB hInv.2.2 hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz hHit hRel)

private theorem op18_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleTombstoneMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  obtain ⟨mkt, _, _, hP1, _, hMLen, _, _, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op18_tombstoneMarket_spec hCall
  obtain ⟨_, h0, hRM⟩ := UserSecurity.parseStrict1_reach hP1
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn (parseStrict1_nonDup hP1)
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨_, _, _, _, _, _, _, _, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  exact pKey_unch_of_mkt_only df c metas signers ix sPost hB hAct hjm hndM hMSz fun x _ hNotM =>
    hFrame x fun hEq => hNotM (by subst hEq; unfold UserSecurity.inSpan; rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)]; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)

private theorem op19_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) ev ∧
      (ChainClosedPflOk df pKey (commitTx c metas signers sPost) → ev = .closedFlat) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨acc, auth, destRaw, dest, _, _, sz, hP3, hResDup, hAuthSig, _, hSzLe, hKind, hBody⟩ := UserSecurity.compiled_op19_closeAccount_spec hCall
  obtain ⟨_, _, _, _, _, _, hP3z, hResZ, hZeroFn⟩ := compiled_op19_portfolio_zeroes_cap hCall
  rw [hP3] at hP3z; cases hP3z; rw [hResDup] at hResZ; cases hResZ
  obtain ⟨n, h0, _, _, hRAcc, hRAuth, hRDestRaw⟩ := UserSecurity.parse3_reach hP3
  have ⟨ndAcc, ndAuth, hAccNeDestK⟩ : sPre.mem acc = ABI.nonDupMarker ∧ sPre.mem auth = ABI.nonDupMarker ∧
      LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr acc) ≠ LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr dest) := by
    unfold Program.handleCloseAccount at hCall
    obtain ⟨⟨_, _, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse3_ok_pure hp0; subst s0; rw [hP3] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := ChainLift.perc_requireNonDup_ok ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := ChainLift.perc_requireNonDup_ok ha2; subst a2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.resolveDup_ok_pure ha3; subst a3; rw [hResDup] at ha3; cases ha3
    obtain ⟨_, a4, ha4, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure ha4; subst a4
    obtain ⟨_, _, ha5, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha5] at k0
    obtain ⟨_, _, ha6, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha6] at k0
    obtain ⟨_, _, ha7, _⟩ := bind_ok_elim k0; exact ⟨d1, d2, (ChainOpSplSwaps.requireKeyNe_ok ha7).2⟩
  have ⟨hRDest, ndDest⟩ : UserSecurity.AccInTx n acc sPre dest ∧ sPre.mem dest = ABI.nonDupMarker := by
    rcases resolveDup_nonDup ndAuth hResDup with ⟨rfl, hnd⟩ | rfl; exact ⟨hRDestRaw, hnd⟩; exact ⟨hRAuth, ndAuth⟩
  obtain ⟨ja, hja, rfl, _, hndAFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRAcc
  obtain ⟨jau, hjau, rfl, _, hndAuFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRAuth
  obtain ⟨jdst, hjdst, rfl, _, hndDstFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDest
  have hndA := hndAFn ndAcc; have hndAu := hndAuFn ndAuth; have hndDst := hndDstFn ndDest
  have hIa := slotInfo c metas signers ix df.percProgId hB hja hndA
  have hSzLeC : sz.toNat ≤ (c.acctOrEmpty (metas[ja]'hja).key).data.size := by
    have hSzLt := hB.2.1 (metas[ja]'hja) (List.getElem_mem hja)
    rwa [hIa.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hSzLe
  have hDisjADst : UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja)) sz
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset) 8 := by
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hja hjdst (fun h => by subst h; exact hAccNeDestK rfl) hndA hndDst
    have hPDa := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by omega)
    have hIdst := slotInfo c metas signers ix df.percProgId hB hjdst hndDst
    have hL72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    unfold UserSecurity.spansDisjoint; rw [hPDa, hL72]; have : (8 : UInt64).toNat = 8 := rfl
    rcases hD with d | d
    · left; omega
    · right; omega
  have hABuf := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hja hndA (sz := sz) hSzLeC
  have hDBuf := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdst hndDst (sz := 0) (Nat.zero_le _)
  obtain ⟨_, hFrame⟩ := hBody hABuf hDBuf hDisjADst
  have hNotLam := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) (hnd : SlotND c metas signers j hj) (hndK : SlotND c metas signers k hk) (x : UInt64) h1 h2 hOwn =>
    if h : j = k then h ▸ hOwn else (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk h hnd hndK x h1 h2).2.2.2.1
  have hHdr : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    ⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hFrame x (hdr_not_data c metas signers ix df.percProgId hB hj hja hnd hndA (Or.inl hx) sz hSzLeC) (hNotLam hj hja hnd hndA x (by omega) (by omega) hb.2.2.2.2.2.1) (hNotLam hj hjdst hnd hndDst x (by omega) (by omega) hb.2.2.2.2.2.1),
     fun x hx => let hb := hNB.1 x (Or.inr hx); hFrame x (hdr_not_data c metas signers ix df.percProgId hB hj hja hnd hndA (Or.inr hx) sz hSzLeC) (hNotLam hj hja hnd hndA x (by omega) (by omega) hb.2.2.2.2.2.1) (hNotLam hj hjdst hnd hndDst x (by omega) (by omega) hb.2.2.2.2.2.1)⟩
  by_cases hHit : (metas[ja]'hja).key = pKey
  · have hAct0 := hAct
    obtain ⟨pA, hPAcc, _, hPSz0, hPMag, _, _⟩ := hAct
    have hOrP : c.acctOrEmpty (metas[ja]'hja).key = pA := by unfold Chain.acctOrEmpty; rw [hHit, hPAcc]
    have hM := slot_magic_read c metas signers ix df.percProgId hB hja hndA hOrP (by rw [hPSz0]; decide)
    rcases hKind with ⟨hMagP, hSzEq, hEqO, hCap0, hLock0⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
    · subst hSzEq
      have hSigU := signer_of_pflOwner_slot df c metas signers ix hB hAct0 hja hjau hndA hndAu hHit hAuthSig hEqO
      have hPreCap0 : chainPflTotalCap c pKey = 0 := by
        have hC := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hja hndA PflOff.capital.toNat (by rw [hOrP, hPSz0]; decide)
        have hL := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hja hndA PflOff.totalLockedMm.toNat (by rw [hOrP, hPSz0]; decide)
        rw [hOrP, show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl] at hC
        rw [hOrP, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl] at hL
        unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty; rw [hPAcc, ← hC, ← hL, hCap0, hLock0.1]; rfl
      have ⟨hZCap, hZLock⟩ := hZeroFn hMagP hABuf hDBuf hDisjADst
      have hPostCap0 : chainPflTotalCap (commitTx c metas signers sPost) pKey = 0 := by
        rcases commitTx_accts_cases c metas signers sPost pKey with hRO | ⟨j', hj', hkj', hWrt', hnd', _⟩
        · unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty; rw [hRO]; exact hPreCap0
        · have hjj : j' = ja := if h : j' = ja then h else absurd (hkj'.trans hHit.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hja h hnd' hndA)
          subst j'
          obtain ⟨pA', hPA', _, _, _, _, _, _, hR64, _⟩ :=
            commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPAcc ja hja hHit hndA hWrt' (hHdr ja hja hndA).1 (hHdr ja hja hndA).2
          unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty
          rw [hPA', hR64 PflOff.capital.toNat (by rw [hPSz0]; decide), hR64 PflOff.totalLockedMm.toNat (by rw [hPSz0]; decide),
              show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl, hZCap, hZLock]; rfl
      exact ⟨.closedFlat, ⟨hSigU, hPreCap0, hPostCap0⟩, fun _ => rfl⟩
    · rw [hM, show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hm; exact absurd hm (by decide)
    · rw [hM, show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hm; exact absurd hm (by decide)
  · exact ev_of_noop (noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
      (Mut := fun j => j = ja) (fun j hj hnd hne =>
        have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
        ⟨hHdr j hj hnd, fun x hx => let hb := hNB.2 x hx; hFrame x (data_not_other_data c metas signers ix df.percProgId hB hj hja hne hnd hndA hx sz hSzLeC) (hNotLam hj hja hnd hndA x (by omega) (by omega) hb.2.2.2.1) (hNotLam hj hjdst hnd hndDst x (by omega) (by omega) hb.2.2.2.1)⟩)
      pKey fun _ _ _ _ hkj _ h => hHit (h ▸ hkj)))

private theorem op20_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleSweepSurplus ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨_, dex, feeVaultTok, vaultPda, _, _, h0, hRD, hRFV, hRV, ndD, ndFV, ndV, hDLen, _, hVpOwnPre, hFVOwnPre, _, _, _, _, hGenFrame, _⟩ :=
    op20_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jfv, hjfv, rfl, _, hndFVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRFV
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndFV := hndFVFn ndFV; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hDNeP : (metas[jd]'hjd).key ≠ pKey := fun hEq => by
    obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hAct; unfold Chain.acctOrEmpty at hDSz; rw [hEq, hPEq, hPSz0] at hDSz; exact absurd hDSz (by decide)
  exact pKey_unch_of_2data_2spl df c metas signers ix sPost hB hAct hjd hjd hjv hjfv hndD hndD hndV hndFV hDSz hDSz hVpOwnPre hFVOwnPre
    hDNeP hDNeP (fun x hx h1 _ h3 h4 => hGenFrame x hx h1 h3 h4)

private theorem op21_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleClaimReward ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨_, dex, mkt, destTok, vaultPda, _, _, h0, hRD, hRM, hRDT, hRV, ndD, ndM, ndDT, ndV, hDLen, hMLen, _, _, hVpOwnPre, hDTOwnPre, _, _, _, _, hGenFrame, _⟩ :=
    op21_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have hPDm := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have hMRewAcc := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.rewardAccrued)
    (by rw [hPDm]; have : MktOff.size.toNat = 416 := rfl; have : MktOff.rewardAccrued.toNat = 360 := rfl; omega)
  exact pKey_unch_of_2data_2spl df c metas signers ix sPost hB hAct hjd hjm hjv hjdt hndD hndM hndV hndDT hDSz hMSz hVpOwnPre hDTOwnPre
    (fun hEq => by obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hAct; unfold Chain.acctOrEmpty at hDSz; rw [hEq, hPEq, hPSz0] at hDSz; exact absurd hDSz (by decide))
    (fun hEq => by obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hAct; unfold Chain.acctOrEmpty at hMSz; rw [hEq, hPEq, hPSz0] at hMSz; exact absurd hMSz (by decide))
    (fun x hx h1 h2 h3 h4 => hGenFrame x hx h1 (fun hin => h2 (by unfold inSpanNat at hin ⊢; rw [hMRewAcc] at hin; have : MktOff.size.toNat = 416 := rfl; have : MktOff.rewardAccrued.toNat = 360 := rfl; omega)) h3 h4)

private theorem op22_bounded_ev (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hAct : ChainActivePflOk df u pKey c)
    (hCall : Program.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedEventValid df u pKey signers c (commitTx c metas signers sPost) .noop ∧
    ¬ ChainClosedPflOk df pKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨n, pfl, owner, _, _, h0, hn2, hOwnCur, hOwnSig, _, hPLen, _, hOwnKey, hBody⟩ := UserSecurity.compiled_op22_setPortfolioMatcher_spec hCall
  have ⟨ndP, ndO⟩ : sPre.mem pfl = ABI.nonDupMarker ∧ sPre.mem owner = ABI.nonDupMarker := by
    unfold Program.handleSetPortfolioMatcher at hCall
    obtain ⟨⟨_, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure hp0; subst s0; rw [h0] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.nextCursor_ok_pure ha2; subst a2; rw [hOwnCur] at ha2; cases ha2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := ChainLift.perc_requireNonDup_ok ha3; subst a3
    obtain ⟨_, _, ha4, _⟩ := bind_ok_elim k0; exact ⟨d1, (ChainLift.perc_requireNonDup_ok ha4).1⟩
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨0, by omega, .zero⟩
  obtain ⟨jo, hjo, rfl, _, hndOFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨1, by omega, .next .zero hOwnCur⟩
  have hndP := hndPFn ndP; have hndO := hndOFn ndO
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  obtain ⟨hPflMeta, hCapEq, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp hndP (sz := PflOff.size) (by rw [hPSz]; decide))
  have hFitMc : PflOff.matcherCtx.toNat + (32 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jp]'hjp).key).data.size := by rw [hPSz]; decide
  have hHdr : ∀ j (hj : j < metas.length), SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hnd =>
    ⟨fun x hx => hFrame x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inl hx) PflOff.matcherCtx 32 hFitMc),
     fun x hx => hFrame x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inr hx) PflOff.matcherCtx 32 hFitMc)⟩
  by_cases hHit : (metas[jp]'hjp).key = pKey
  · have hSigU := signer_of_pflOwner_slot df c metas signers ix hB hAct hjp hjo hndP hndO hHit hOwnSig hOwnKey
    have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hAct hjp hHit hndP (hHdr jp hjp hndP) hPflMeta.1
    have hLegsEq := commitTx_pfl_allLegs_eq_of_mem df c metas signers ix sPost hB hAct hjp hHit hndP (hHdr jp hjp hndP) fun i hi1 hi2 => by
      have hIp := slotInfo c metas signers ix df.percProgId hB hjp hndP; rw [hPSz] at hIp
      have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by omega)
      have hI := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) (k := i) (by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega)
      have h112 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) (b := PflOff.matcherCtx) (by rw [hPD]; have : PflOff.matcherCtx.toNat = 112 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
      exact hFrame _ fun hin => by unfold UserSecurity.inSpan at hin; rw [hI, h112] at hin; have : PflOff.matcherCtx.toNat = 112 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega
    have hCapChainEq : chainPflTotalCap (commitTx c metas signers sPost) pKey = chainPflTotalCap c pKey := by
      rcases commitTx_accts_cases c metas signers sPost pKey with hRO | ⟨j', hj', hkj', hWrt', hnd', _⟩
      · unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty; rw [hRO]
      · have hjj : j' = jp := if h : j' = jp then h else absurd (hkj'.trans hHit.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hjp h hnd' hndP)
        subst j'
        obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hAct
        have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hHit, hPEq]
        obtain ⟨pA', hPA', _, _, _, _, _, _, hR64, _⟩ :=
          commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPEq jp hjp hHit hndP hWrt' (hHdr jp hjp hndP).1 (hHdr jp hjp hndP).2
        have hC := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp hndP PflOff.capital.toNat (by rw [hOr, hPSz0]; decide)
        have hL := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp hndP PflOff.totalLockedMm.toNat (by rw [hOr, hPSz0]; decide)
        rw [hOr, show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl] at hC
        rw [hOr, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl] at hL
        unfold chainPflTotalCap chainPflFreeCap chainPflTotalLocked Chain.acctOrEmpty
        rw [hPA', hPEq, hR64 PflOff.capital.toNat (by rw [hPSz0]; decide), hR64 PflOff.totalLockedMm.toNat (by rw [hPSz0]; decide),
            show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl, show UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm from rfl,
            ← hC, ← hL]; unfold UserSecurity.pflCap at hCapEq; exact hCapEq
    exact ⟨Or.inr ⟨hSigU, hCapChainEq, hLegsEq⟩, hNotCl⟩
  · exact noop_of_acctDataUnch hAct (acctUnch_of_not_mut c metas signers ix df.percProgId sPost hB
      (Mut := fun j => j = jp) (fun j hj hnd hne => ⟨hHdr j hj hnd, fun x hx => hFrame x (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjp hne hnd hndP hx PflOff.matcherCtx 32 hFitMc)⟩)
      pKey fun _ _ _ _ hkj _ h => hHit (h ▸ hkj))

/-- **Master 24-Opcode Compiled `Program.dispatch` Bounded Attribution (`targetTx_bounded_ledger_step`)**:
    Covers ALL 24 opcodes of `Percolator.Program.dispatch` under `defaultCpiHandler` (`targetTx` & `inboundCpi`),
    producing `BoundedStepPost` with ZERO arbitrary `capDelta : Int` fields! -/
theorem targetTx_bounded_ledger_step
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey : Pubkey}
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    BoundedStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hActStep := UserLedger.targetTx_active_user_ledger_step df tcb c metas signers ix sPost hVaultNotSig hB hInv hDisp
  refine boundedStepPost_of_activeStepPost hActStep ?_
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  unfold Program.dispatch at hDisp
  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k0⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  by_cases h00 : op == IxOp.initDex
  · simp only [h00, ↓reduceIte] at k2; exact ev_of_noop (op0_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h00, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h01 : op == IxOp.updateCreateFee
  · simp only [h01, ↓reduceIte] at k2; unfold Program.handleUpdateCreateFee at k2; cases k2
  simp only [h01, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h02 : op == IxOp.createMarket
  · simp only [h02, ↓reduceIte] at k2; exact ev_of_noop (op2_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h02, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h03 : op == IxOp.updateMarketAuth
  · simp only [h03, ↓reduceIte] at k2; unfold Program.handleUpdateMarketAuth at k2; cases k2
  simp only [h03, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h04 : op == IxOp.updateOracle
  · simp only [h04, ↓reduceIte] at k2; exact ev_of_noop (op4_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h04, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h05 : op == IxOp.initPortfolio
  · simp only [h05, ↓reduceIte] at k2; exact ev_of_noop (op5_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h05, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h06 : op == IxOp.depositCollateral
  · simp only [h06, ↓reduceIte] at k2; exact op6_bounded_ev df c metas signers ix sPost hB hInv k2
  simp only [h06, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h07 : op == IxOp.withdrawCollateral
  · simp only [h07, ↓reduceIte] at k2; exact op7_bounded_ev df c metas signers ix sPost hB hInv k2
  simp only [h07, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h08 : op == IxOp.depositInsurance
  · simp only [h08, ↓reduceIte] at k2; exact ev_of_noop (op8_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h08, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h09 : op == IxOp.withdrawInsurance
  · simp only [h09, ↓reduceIte] at k2; exact ev_of_noop (op9_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h09, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h10 : op == IxOp.refreshLeg
  · simp only [h10, ↓reduceIte] at k2; exact op10_bounded_ev df c metas signers ix sPost hB hInv k2
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h11 : op == IxOp.trade
  · simp only [h11, ↓reduceIte] at k2; exact op11_bounded_ev df c metas signers ix sPost hB hInv k2
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h12 : op == IxOp.liquidate
  · simp only [h12, ↓reduceIte] at k2; exact op12_bounded_ev df c metas signers ix sPost hB hInv k2
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h13 : op == IxOp.clearDeadLeg
  · simp only [h13, ↓reduceIte] at k2; exact op13_bounded_ev df c metas signers ix sPost hB hInv k2
  simp only [h13, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h14 : op == IxOp.startWindDown
  · simp only [h14, ↓reduceIte] at k2; exact ev_of_noop (op14_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h14, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h15 : op == IxOp.forceClosePair
  · simp only [h15, ↓reduceIte] at k2; exact op15_bounded_ev df c metas signers ix sPost hB hInv k2
  simp only [h15, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h16 : op == IxOp.resolveMarket
  · simp only [h16, ↓reduceIte] at k2; exact ev_of_noop (op16_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h16, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h17 : op == IxOp.claimResolved
  · simp only [h17, ↓reduceIte] at k2; exact op17_bounded_ev df c metas signers ix sPost hB hInv k2
  simp only [h17, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h18 : op == IxOp.tombstoneMarket
  · simp only [h18, ↓reduceIte] at k2; exact ev_of_noop (op18_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h18, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h19 : op == IxOp.closeAccount
  · simp only [h19, ↓reduceIte] at k2; exact op19_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2
  simp only [h19, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h20 : op == IxOp.sweepSurplus
  · simp only [h20, ↓reduceIte] at k2; exact ev_of_noop (op20_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h20, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h21 : op == IxOp.claimReward
  · simp only [h21, ↓reduceIte] at k2; exact ev_of_noop (op21_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h21, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h22 : op == IxOp.setPortfolioMatcher
  · simp only [h22, ↓reduceIte] at k2; exact ev_of_noop (op22_bounded_ev df c metas signers ix sPost hB hInv.2.2 k2)
  simp only [h22, Bool.false_eq_true, ↓reduceIte] at k2; by_cases h23 : op == IxOp.tradeWithMatcher
  · simp only [h23, ↓reduceIte] at k2
    exact (ChainBridge.op23_defaultCpi_fails hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) k2).elim
  simp only [h23, Bool.false_eq_true, ↓reduceIte] at k2; cases k2

/-! ===========================================================================
    SECTION 4C: OP 23 (`TradeWithMatcher`) BOUNDED ATTRIBUTION UNDER `CpiPolicy`
    =========================================================================== -/

private theorem parseIxOnly_withCpi_b (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) {r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr} :
    Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok r (serializeTxWithCpi c metas signers ix progId hCpi) →
    Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok r (serializeTx c metas signers ix progId) := fun h => by
  have h1 := (cfs_parseIxOnly (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler (serializeTxWithCpi c metas signers ix progId hCpi) _ r h
  rwa [show { serializeTxWithCpi c metas signers ix progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix progId from with_cpi_default (serializeTx_resets_runtime c metas signers ix progId).2.2.1] at h1

private theorem nextCursor_withCpi_b (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) {a b : AccountView} :
    AccountView.nextCursor a (serializeTxWithCpi c metas signers ix progId hCpi) = .ok b (serializeTxWithCpi c metas signers ix progId hCpi) →
    AccountView.nextCursor a (serializeTx c metas signers ix progId) = .ok b (serializeTx c metas signers ix progId) := fun h => by
  have h1 := (cfs_nextCursor (R := fun _ => False) a).1 defaultCpiHandler (serializeTxWithCpi c metas signers ix progId hCpi) _ b h
  rwa [show { serializeTxWithCpi c metas signers ix progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix progId from with_cpi_default (serializeTx_resets_runtime c metas signers ix progId).2.2.1] at h1

private theorem of_mem_eq_b {s1 s2 : SvmState} (h : s1.mem = s2.mem) :
    (∀ p, s1.readU32 p = s2.readU32 p) ∧ (∀ p, s1.readU64 p = s2.readU64 p) ∧
    (∀ p, UserSecurity.readPubkey s1 p = UserSecurity.readPubkey s2 p) ∧
    (∀ p, LeanSVM.Verify.readPubkey s1 p = LeanSVM.Verify.readPubkey s2 p) ∧
    (∀ p sPost, UserSecurity.PflMetaEq p s1 sPost → UserSecurity.PflMetaEq p s2 sPost) := by
  have h32 : ∀ p, s1.readU32 p = s2.readU32 p := fun p => by unfold SvmState.readU32; rw [h]
  have h64 : ∀ p, s1.readU64 p = s2.readU64 p := fun p => by unfold SvmState.readU64 SvmState.readU32; rw [h]
  have hUP : ∀ p, UserSecurity.readPubkey s1 p = UserSecurity.readPubkey s2 p := fun p => by unfold UserSecurity.readPubkey; rw [h64, h64, h64, h64]
  have hLP : ∀ p, LeanSVM.Verify.readPubkey s1 p = LeanSVM.Verify.readPubkey s2 p := fun p => by unfold LeanSVM.Verify.readPubkey; rw [h64, h64, h64, h64]
  exact ⟨h32, h64, hUP, hLP, fun p sPost hP => ⟨by rw [← h32]; exact hP.1, by rw [← hUP]; exact hP.2.1, by rw [← hUP]; exact hP.2.2⟩⟩

private theorem nonDup_of_marker_b (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hM : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = ABI.nonDupMarker) :
    SlotND c metas signers j hj := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hS := hv.slotsValid j hj'; unfold ValidAccSlot at hS
  cases hD : ((txAccSpecs c metas signers)[j]'hj').isDup with
  | false => exact hD
  | true =>
    simp only [hD, ↓reduceIte] at hS
    exact False.elim (hS.2 (hS.1.symm.trans hM))

/-- **Op 23 (`TradeWithMatcher`)** bounded active-user step under ANY external matcher `hCpi`
    satisfying `CpiPolicy df.percProgId hCpi` — ZERO `hMatcherLaw`, ZERO `hNoDup`!
    - If `takerPfl = pKey`: emits `.matcherTrade true matcherCtxKey k` with `u ∈ signers`, `1 ≤ k ≤ 8`.
    - If `lpPfl = pKey`: emits `.matcherTrade false matcherCtxKey k` with exact LP opt-in
      `chainPflMatcherCtx c pKey = matcherCtxKey ≠ Pubkey.zero`, `1 ≤ k ≤ 8`.
    - Otherwise (any third party): bit-identical `(c'.acctOrEmpty pKey).data = (c.acctOrEmpty pKey).data` → `.noop`! -/
theorem matcherTx_bounded_ledger_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState) {u pKey : Pubkey}
    (hPol : CpiPolicy df.percProgId hCpi)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ActiveUserLedgerInv df u pKey c)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    BoundedStepPost df u pKey c (commitTx c metas signers sPost) signers := by
  have hActStep := UserLedger.matcherTx_active_user_ledger_step df c metas signers ix hCpi sPost hPol hB hInv hCall
  refine boundedStepPost_of_activeStepPost hActStep ?_
  let sPre0 := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hSpEq : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).stackSp = sPre0.stackSp := rfl
  have hMemW : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).mem = sPre0.mem := rfl
  obtain ⟨hR32, hR64, hUPk, hLPk, hPM⟩ := of_mem_eq_b hMemW
  have hMatcherLaw := ChainBridge.cpiPolicy_implies_agaveMatcherCpiLaw df.percProgId hCpi hPol
  obtain ⟨kAcc, hkAcc1, _, _, hAccND, _⟩ :=
    Op23MatcherDerive.op23_handleTradeWithMatcher_accessed_nonDup c metas signers ix df.percProgId hCpi sPost hB hCall
  have hND05 : ∀ j (hj : j < metas.length), j < 6 → SlotND c metas signers j hj := fun j hj hj6 => hAccND j hj (by omega)
  obtain ⟨n, k, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, afterMkts, ix0, progId0, mkts,
    hP0, hN1, hN2, hN3, hN4, hN5, hk1, hk8, hnk, hMktsLen, hSigT, hTNeL,
    hDexOwn, hDexLen, hDexMag, hTpOwn, hTpLen, hTpMag, hLpOwn, hLpLen, hLpMag,
    hTpDex, hLpDex, hTpOwnKey, hMcKey, hMpNeP, hMcOwn, _, hMktReach, hMktValid, hBody⟩ :=
    UserSecurity.compiled_op23_tradeWithMatcher_spec_agave hMatcherLaw (by rw [hSpEq, hRes.1]; decide) (by rw [hSpEq, hRes.1]; decide) hCall
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, hP0', hN1', hN2', hN3', hN4', hN5', _, _, hLpMcNZ, _, _, _, _⟩, _, _⟩ :=
    compiled_op23_matcher_leg_and_spread_bounds hPol (by rw [hSpEq, hRes.1]; decide) (by rw [hSpEq, hRes.1]; decide) hCall
  rw [hP0] at hP0'; cases hP0'; rw [hN1] at hN1'; cases hN1'; rw [hN2] at hN2'; cases hN2'
  rw [hN3] at hN3'; cases hN3'; rw [hN4] at hN4'; cases hN4'; rw [hN5] at hN5'; cases hN5'
  have hP0_0 := parseIxOnly_withCpi_b c metas signers ix df.percProgId hCpi hP0
  have hProgInfo := parseIxOnly_progPtr_info c metas signers ix df.percProgId hB hP0_0
  have hProgEq := parseIxOnly_progId_eq c metas signers ix df.percProgId hB hP0_0
  have hv := serializeTx_valid_input c metas signers ix df.percProgId hB.1 hB.2.1 hB.2.2
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hP0_v := LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid hv
  rw [hP0_v] at hP0_0; cases hP0_0
  have hnNat : (UInt64.ofNat (txAccSpecs c metas signers).length).toNat = metas.length := by
    rw [hLenS, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.1; omega)]
  have h6Lt : 6 < metas.length := by omega
  have hAcc0 : accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 = Input.firstAccount ACC_MEM_LO := by
    have : accOffsetNat (txAccSpecs c metas signers) 0 = 0 := by cases (txAccSpecs c metas signers) <;> rfl
    unfold accPtr Input.firstAccount; rw [this]; exact u64_add_0 _
  have hR0 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) sPre0 0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) := .zero
  have hR1 := UserSecurity.CursorReachableN.next hR0 (nextCursor_withCpi_b c metas signers ix df.percProgId hCpi hN1)
  have hR2 := UserSecurity.CursorReachableN.next hR1 (nextCursor_withCpi_b c metas signers ix df.percProgId hCpi hN2)
  have hR3 := UserSecurity.CursorReachableN.next hR2 (nextCursor_withCpi_b c metas signers ix df.percProgId hCpi hN3)
  have hR4 := UserSecurity.CursorReachableN.next hR3 (nextCursor_withCpi_b c metas signers ix df.percProgId hCpi hN4)
  have hR5 := UserSecurity.CursorReachableN.next hR4 (nextCursor_withCpi_b c metas signers ix df.percProgId hCpi hN5)
  have hIdxOfReach : ∀ (idx : Nat) (hidx : idx < metas.length) (a : AccountView),
      UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) sPre0 idx a →
      a = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx := fun idx hidx a hr =>
    ChainOpFrames.cursorReachable_accPtr hv idx a (by rw [hLenS]; exact hidx) (hAcc0 ▸ hr)
  have hTpEq := hIdxOfReach 1 (by omega) _ hR1; have hToEq := hIdxOfReach 2 (by omega) _ hR2
  have hLpEq := hIdxOfReach 3 (by omega) _ hR3; have hMpEq := hIdxOfReach 4 (by omega) _ hR4
  have hMcEq := hIdxOfReach 5 (by omega) _ hR5
  have hND0 := hND05 0 (by omega) (by decide); have hND1 := hND05 1 (by omega) (by decide)
  have hND2 := hND05 2 (by omega) (by decide); have hND3 := hND05 3 (by omega) (by decide)
  have hND4 := hND05 4 (by omega) (by decide); have hND5 := hND05 5 (by omega) (by decide)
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
  have hCombMc : ∀ d a, UserSecurity.CursorReachableN matcherCtx (serializeTxWithCpi c metas signers ix df.percProgId hCpi) d a →
      UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) sPre0 (5 + d) a := by
    intro d a hr; induction hr with | zero => exact hR5 | next _ hst ih => exact .next ih (nextCursor_withCpi_b c metas signers ix df.percProgId hCpi hst)
  have ⟨hAfterReach, hAfterNd, hMktReachR⟩ := hMktReach (fun d a hd hr => by
    have hidx : 5 + d < metas.length := by omega
    rw [hIdxOfReach (5 + d) hidx a (hCombMc d a hr)]
    have hPtrN := hv.accPtr_toNat (Nat.le_of_lt (hLenS ▸ hidx))
    have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
    refine ⟨by omega, fun hM => ?_⟩
    have hnd := nonDup_of_marker_b c metas signers ix df.percProgId hB hidx hM
    have hIA := slotInfo c metas signers ix df.percProgId hB hidx hnd; omega) hDexVB hProgInfo.1 hProgInfo.2.1
  have hMktIdx : ∀ m ∈ mkts, ∃ idx : Nat, ∃ hidx : idx < metas.length, 6 ≤ idx ∧
      SlotND c metas signers idx hidx ∧
      m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx ∧ (c.acctOrEmpty (metas[idx]'hidx).key).data.size = MktOff.size.toNat := fun m hm => by
    obtain ⟨d, hd, hrm, hmLen, hmNd⟩ := hMktReachR m hm; have hidx : 5 + (d + 1) < metas.length := by omega
    have hEq := hIdxOfReach (5 + (d + 1)) hidx m (hCombMc (d + 1) m hrm)
    have hnd := nonDup_of_marker_b c metas signers ix df.percProgId hB hidx (by rw [← hEq]; exact hmNd)
    exact ⟨5 + (d + 1), hidx, by omega, hnd, hEq, slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hidx hnd ((hR64 _).symm.trans (hEq ▸ hmLen))⟩
  have hMktVB : ∀ m ∈ mkts, UserSecurity.ValidAccBuf m MktOff.size := fun m hm => by
    obtain ⟨idx, hidx, _, hnd, rfl, hSz⟩ := hMktIdx m hm
    exact serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hidx hnd (by rw [hSz]; decide)
  have ⟨hMktMetaPre, _⟩ := hMktValid hDexVB hProgInfo.1 hProgInfo.2.1 hMktVB
  have hMcDisjData : ∀ {j : Nat} (hj : j < metas.length), j ≠ 5 → SlotND c metas signers j hj →
      ∀ (lj : UInt64), lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size →
      ∀ a, UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lj a →
        ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) := fun {j} hj hj5 hndj lj hlj a ha => by
    rw [hMcEq]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hndj
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj hj5.symm hND5 hndj
    have hPD := ChainLift.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    unfold UserSecurity.inSpan at ha; rw [hPD] at ha; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rcases hD with d | d <;> omega
  have hMpKeyB : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat ∧ (AccountView.keyPtr matcherProg).toNat + 32 < 2 ^ 64 := by
    rw [hMpEq, ChainLift.keyPtr_toNat (by omega)]; omega
  have hProgEqU : UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) =
      ⟨df.percProgId.w0, df.percProgId.w1, df.percProgId.w2, df.percProgId.w3⟩ := by
    rw [hUPk]
    simp only [UserSecurity.readPubkey, UserSecurity.Pubkey.mk.injEq]
    exact ⟨congrArg Pubkey.w0 hProgEq, congrArg Pubkey.w1 hProgEq, congrArg Pubkey.w2 hProgEq, congrArg Pubkey.w3 hProgEq⟩
  have hExtraReq : 7 + k.toNat ≤ (UInt64.ofNat (txAccSpecs c metas signers).length).toNat →
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr afterMkts).toNat ∧ (AccountView.keyPtr afterMkts).toNat + 32 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧ (AccountView.keyPtr lpPfl).toNat + 32 < 2 ^ 64 ∧
      UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr afterMkts) ≠
        UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr matcherCtx) ∧
      UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr lpPfl) ≠
        UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr matcherCtx) := by
    intro h7k
    have hIdx6k : 5 + (k.toNat + 1) < metas.length := by omega
    have hAfEq := hIdxOfReach (5 + (k.toNat + 1)) hIdx6k afterMkts (hCombMc (k.toNat + 1) afterMkts hAfterReach)
    have hAfLo : UserSecurity.ACC_MEM_LO.toNat ≤ afterMkts.toNat := by
      have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      rw [hAfEq]; have := hv.accPtr_toNat (Nat.le_of_lt (hLenS ▸ hIdx6k)); omega
    have hNdAf := nonDup_of_marker_b c metas signers ix df.percProgId hB hIdx6k (by rw [← hAfEq]; exact hAfterNd h7k hAfLo)
    have hAfInfo := slotInfo c metas signers ix df.percProgId hB hIdx6k hNdAf
    have hAfK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr afterMkts).toNat ∧ (AccountView.keyPtr afterMkts).toNat + 32 < 2 ^ 64 := by
      rw [hAfEq, ChainLift.keyPtr_toNat (by omega)]; omega
    have hLpK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧ (AccountView.keyPtr lpPfl).toNat + 32 < 2 ^ 64 := by
      rw [hLpEq, ChainLift.keyPtr_toNat (by omega)]; omega
    refine ⟨hAfK.1, hAfK.2, hLpK.1, hLpK.2, fun heq => ?_, fun heq => ?_⟩
    · have hL := readPubkey_eq_of_user ((hUPk _).symm.trans (heq.trans (hUPk _)))
      rw [hAfEq, hMcEq, hAfInfo.2.2.2.1, hMcInfo.2.2.2.1] at hL
      exact txAccSpecs_nonDup_key_ne c metas signers hIdx6k (by omega) (by omega) hNdAf hND5 hL
    · have hL := readPubkey_eq_of_user ((hUPk _).symm.trans (heq.trans (hUPk _)))
      rw [hLpEq, hMcEq, hLpInfo.2.2.2.1, hMcInfo.2.2.2.1] at hL
      exact txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by decide) hND3 hND5 hL
  have hMktVL2 : ∀ m ∈ mkts, UserSecurity.ValidLayout2 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (AccountView.dataPtr m)
      (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) := fun m hm => by
    obtain ⟨idx, hidx, _, hnd, rfl, hSz⟩ := hMktIdx m hm; rw [hTpEq, hLpEq]
    exact vl2_of_eq c metas signers ix df.percProgId hB (by omega) hidx (by omega) (by omega) hND0 hnd hND1 hND3 hDSz hSz hTpSz hLpSz (by decide)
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
      rw [hOr, show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl] at h64; rw [h64]
      exact hInv.2.1 _ mA hC (by rw [← hOr, ← hIm.2.2.2.2.1]; exact (readPubkey_eq_of_user ((hUPk _).symm.trans (hMO.trans (hUPk _)))).trans hProgEq) hOldSz hMagM
  obtain ⟨_, hFrame, _, hTpMeta, hLpMeta, _, _, _, _, _, _, _, _, _⟩ :=
    hBody mcLen (by rw [hMcEq]; exact hR64 _) hDexVB
      (by rw [hMcEq]; exact hMcInfo.1) (by rw [hMcEq, hMcLenNat]; exact hMcInfo.2.1)
      hMpKeyB.1 hMpKeyB.2 hProgInfo.1 hProgInfo.2.1 hProgEqU hExtraReq hMktVB hMktVL2
      (fun x hx y hy hxy => by
        obtain ⟨ix1, hix1, _, hnd1, rfl, hSz1⟩ := hMktIdx x hx; obtain ⟨ix2, hix2, _, hnd2, rfl, hSz2⟩ := hMktIdx y hy
        exact slot_disj_data_pair c metas signers ix df.percProgId hB hix1 hix2 (fun h => hxy (by subst h; rfl)) hnd1 hnd2 (Nat.le_of_eq hSz1.symm) (Nat.le_of_eq hSz2.symm))
      (hMcDisjData (j := 0) (by omega) (by decide) hND0 DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (by rw [hTpEq]; exact hMcDisjData (j := 1) (by omega) (by decide) hND1 PflOff.size (by rw [hTpSz]; exact Nat.le_refl _))
      (by rw [hLpEq]; exact hMcDisjData (j := 3) (by omega) (by decide) hND3 PflOff.size (by rw [hLpSz]; exact Nat.le_refl _))
      (fun m hm => by obtain ⟨idx, hidx, hge6, hnd, rfl, hSz⟩ := hMktIdx m hm; exact hMcDisjData hidx (by omega) hnd MktOff.size (by rw [hSz]; exact Nat.le_refl _))
      (fun m hm => by rw [hR64]; exact hMktRewLe m hm)
  have hMcOwn0 := readPubkey_eq_of_user ((hUPk _).symm.trans (hMcOwn.trans (hUPk _)))
  have hMcOwnerNePerc : (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ df.percProgId := fun hEq =>
    readPubkey_ne_of_user (fun h => hMpNeP ((hUPk _).trans (h.trans (hUPk _).symm))) <|
      hMcOwn0.symm.trans ((hMcEq ▸ hMcInfo.2.2.2.2.1).trans (hEq.trans hProgEq.symm))
  have hFrame0 : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.size a →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) PflOff.size a →
      (∀ m ∈ mkts, ¬ UserSecurity.inSpan (AccountView.dataPtr m) MktOff.size a) →
      ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 72 ≤ a.toNat ∧
         a.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + mcLen.toNat + 10240) →
      sPost.mem a = sPre0.mem a := fun a hLo h0' h1' h3' hM' h5' =>
    (hFrame a hLo h0' (by rw [hTpEq]; exact h1') (by rw [hLpEq]; exact h3') hM' (by rw [hMcEq]; exact h5')).trans (congrFun hMemW a)
  have hTpMeta0 := hPM _ _ (hTpEq ▸ hTpMeta); have hLpMeta0 := hPM _ _ (hLpEq ▸ hLpMeta)
  have hMktMemInfo : ∀ j (hj : j < metas.length), accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∈ mkts →
      SlotND c metas signers j hj ∧ (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hm => by
    obtain ⟨idx, hidx, _, hnd, hEq, hSz⟩ := hMktIdx _ hm
    have hji : j = idx := accPtr_injective_b c metas signers ix df.percProgId hB hj hidx hEq
    subst hji; exact ⟨hnd, hSz⟩
  have hHdrUnch : ∀ j (hj : j < metas.length), j ≠ 5 → SlotND c metas signers j hj → SlotHdr c metas signers ix df.percProgId sPost j := fun j hj hj5 hndj => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hndj
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj hj5.symm hND5 hndj
    have hStep := fun x hx => hFrame0 x (hNB.1 x hx).1
      (hdr_not_data c metas signers ix df.percProgId hB hj (by omega) hndj hND0 hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix df.percProgId hB hj (by omega) hndj hND1 hx PflOff.size (by rw [hTpSz]; exact Nat.le_refl _))
      (hdr_not_data c metas signers ix df.percProgId hB hj (by omega) hndj hND3 hx PflOff.size (by rw [hLpSz]; exact Nat.le_refl _))
      (fun m hm => by obtain ⟨idx, hidx, _, hndm, rfl, hSz⟩ := hMktIdx m hm; exact hdr_not_data c metas signers ix df.percProgId hB hj hidx hndj hndm hx MktOff.size (by rw [hSz]; exact Nat.le_refl _))
      (by have hBnd := hNB.1 x hx; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rcases hD with d | d <;> omega)
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  by_cases hHitT : (metas[1]'(by omega)).key = pKey
  · have hSigU : u ∈ signers := signer_of_pflOwner_slot df c metas signers ix hB hInv.2.2 (jp := 1) (jo := 2) (by omega) (by omega) hND1 hND2 hHitT
      (by rw [← hToEq, ← congrFun hMemW]; exact hSigT)
      (by rw [← hToEq, ← hTpEq]; exact (hUPk _).symm.trans (hTpOwnKey.trans (hUPk _)))
    have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 (jp := 1) (by omega) hHitT hND1 (hHdrUnch 1 (by omega) (by decide) hND1) hTpMeta0.1
    exact ⟨.matcherTrade true (metas[5]'(by omega)).key k.toNat, ⟨Or.inl ⟨rfl, hSigU⟩, hk1, hk8⟩, fun hCl => (hNotCl hCl).elim⟩
  · by_cases hHitL : (metas[3]'(by omega)).key = pKey
    · have hMcEqChain : chainPflMatcherCtx c pKey = (metas[5]'(by omega)).key := by
        obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hInv.2.2
        have hOr : c.acctOrEmpty (metas[3]'(by omega)).key = pA := by unfold Chain.acctOrEmpty; rw [hHitL, hPEq]
        have hM112 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB (j := 3) (by omega) hND3 PflOff.matcherCtx.toNat (by rw [hOr, hPSz0]; decide)
        rw [hOr] at hM112
        have hEqL : LeanSVM.Verify.readPubkey sPre0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + PflOff.matcherCtx) =
            LeanSVM.Verify.readPubkey sPre0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) := by
          have h := readPubkey_eq_of_user ((hUPk _).symm.trans (hMcKey.trans (hUPk _)))
          rw [hMcEq, hLpEq] at h; exact h.symm
        unfold chainPflMatcherCtx Chain.acctOrEmpty; rw [hPEq]
        have hM112' : byteArrayReadPubkey pA.data PflOff.matcherCtx.toNat =
            LeanSVM.Verify.readPubkey sPre0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + PflOff.matcherCtx) := by
          simpa [UInt64.ofNat_toNat] using hM112.symm
        exact hM112'.trans (hEqL.trans hMcInfo.2.2.2.1)
      have hMcNZ : (metas[5]'(by omega)).key ≠ Pubkey.zero := fun h0' => by
        obtain ⟨pA, hPEq, _, hPSz0, _, _, _⟩ := hInv.2.2
        have hOr : c.acctOrEmpty (metas[3]'(by omega)).key = pA := by unfold Chain.acctOrEmpty; rw [hHitL, hPEq]
        have hM112 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB (j := 3) (by omega) hND3 PflOff.matcherCtx.toNat (by rw [hOr, hPSz0]; decide)
        rw [hOr] at hM112
        have hZeroC : chainPflMatcherCtx c pKey = Pubkey.zero := hMcEqChain.trans h0'
        unfold chainPflMatcherCtx Chain.acctOrEmpty at hZeroC; rw [hPEq] at hZeroC
        exact hLpMcNZ (by rw [hLPk, hLpEq]; simpa [UInt64.ofNat_toNat] using hM112.trans hZeroC)
      have hNotCl := not_closed_of_slot_magic df c metas signers ix sPost hB hInv.2.2 (jp := 3) (by omega) hHitL hND3 (hHdrUnch 3 (by omega) (by decide) hND3) hLpMeta0.1
      exact ⟨.matcherTrade false (metas[5]'(by omega)).key k.toNat, ⟨Or.inr ⟨rfl, hMcEqChain, hMcNZ⟩, hk1, hk8⟩, fun hCl => (hNotCl hCl).elim⟩
    · exact ev_of_noop (noop_of_acctDataUnch hInv.2.2 fun old hOld => by
        have ⟨hPSz0, hPOwn, _⟩ := pfl_sz_own hInv.2.2 hOld
        obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey old hB hOld fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
          have hN0 : j ≠ 0 := fun h => by subst h; rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide)
          have hN1 : j ≠ 1 := fun h => by subst h; exact hHitT hkj
          have hN3 : j ≠ 3 := fun h => by subst h; exact hHitL hkj
          have hN5 : j ≠ 5 := fun h => by subst h; rw [hOr, hPOwn] at hMcOwnerNePerc; exact hMcOwnerNePerc rfl
          have hNM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∉ mkts := fun hm => by
            have := (hMktMemInfo j hj hm).2; rw [hOr, hPSz0] at this; exact absurd this (by decide)
          have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
          have hD5 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj hN5.symm hND5 hnd
          have hH := hHdrUnch j hj hN5 hnd
          refine ⟨hH.1, hH.2, fun x hx => hFrame0 x (hNB.2 x (by rw [hOr]; exact hx)).1
            (data_not_other_data c metas signers ix df.percProgId hB hj (by omega) hN0 hnd hND0 (by rw [hOr]; exact hx) DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
            (data_not_other_data c metas signers ix df.percProgId hB hj (by omega) hN1 hnd hND1 (by rw [hOr]; exact hx) PflOff.size (by rw [hTpSz]; exact Nat.le_refl _))
            (data_not_other_data c metas signers ix df.percProgId hB hj (by omega) hN3 hnd hND3 (by rw [hOr]; exact hx) PflOff.size (by rw [hLpSz]; exact Nat.le_refl _))
            (fun m hm => by
              obtain ⟨idx, hidx, _, hndm, rfl, hSz⟩ := hMktIdx m hm
              exact data_not_other_data c metas signers ix df.percProgId hB hj hidx (fun h => hNM (h ▸ hm)) hnd hndm (by rw [hOr]; exact hx) MktOff.size (by rw [hSz]; exact Nat.le_refl _))
            (by have hBnd := hNB.2 x (by rw [hOr]; exact hx); have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rcases hD5 with d | d <;> omega)⟩
        exact ⟨a', hA', hO, hD⟩)

/-! ===========================================================================
    SECTION 5: MULTI-TRANSACTION HEADLINE THEOREMS (P12 & P10)
    =========================================================================== -/

/-- Persistent multi-transaction bounded active-user ledger postcondition over
    `ChainBridge.PercolatorBoundedTrace`: tracks `ActiveUserLedgerInv` + a contiguous
    `BoundedLedgerChain` of verified `BoundedTraceEntry` steps (ZERO unconstrained
    `capDelta : Int` fields!) whose `traceNetDelta` telescopes to exact collateral change. -/
def BoundedLedgerTracePost (df : DeploymentFacts) (u pKey : Pubkey)
    (userCanSign : Bool) (c₀ c : Chain) : Prop :=
  (ActiveUserLedgerInv df u pKey c ∧
    ∃ es : List BoundedTraceEntry,
      BoundedLedgerChain df u pKey userCanSign c₀ c es ∧
      (chainPflTotalCap c pKey : Int) - (chainPflTotalCap c₀ pKey : Int) = traceNetDelta pKey es) ∨
  (userCanSign = true ∧
    ∃ (cClose : Chain) (es : List BoundedTraceEntry),
      BoundedLedgerChain df u pKey true c₀ cClose es ∧
      .closedFlat ∈ es.map BoundedTraceEntry.ev ∧
      (0 : Int) - (chainPflTotalCap c₀ pKey : Int) = traceNetDelta pKey es)

private theorem boundedLedgerTracePost_step_of_boundedStepPost
    {df : DeploymentFacts} {u pKey : Pubkey} {userCanSign : Bool} {c₀ c₁ c₂ : Chain} {signers : List Pubkey}
    (hSignGate : userCanSign = false → u ∉ signers)
    (hPre : BoundedLedgerTracePost df u pKey userCanSign c₀ c₁)
    (hStep : ActiveUserLedgerInv df u pKey c₁ → BoundedStepPost df u pKey c₁ c₂ signers) :
    BoundedLedgerTracePost df u pKey userCanSign c₀ c₂ := by
  rcases hPre with ⟨hInv₁, es, hCh, _⟩ | hClosed
  · obtain ⟨hV₂, hRew₂, hPflOrCl, ev, hValid, hClEv⟩ := hStep hInv₁
    have hAllow : BoundedEventAllowedFor userCanSign ev := boundedEventValid_to_allowed hSignGate hValid
    have hCh' : BoundedLedgerChain df u pKey userCanSign c₀ c₂ (es ++ [⟨c₁, c₂, signers, ev⟩]) :=
      boundedLedgerChain_snoc hCh hValid hAllow
    have hSum' : (chainPflTotalCap c₂ pKey : Int) - (chainPflTotalCap c₀ pKey : Int) =
        traceNetDelta pKey (es ++ [⟨c₁, c₂, signers, ev⟩]) :=
      boundedLedgerChain_telescopes hCh'
    rcases hPflOrCl with hAct₂ | ⟨hSigU, hCl₂, _⟩
    · exact Or.inl ⟨⟨hV₂, hRew₂, hAct₂⟩, es ++ [⟨c₁, c₂, signers, ev⟩], hCh', hSum'⟩
    · have hCanTrue : userCanSign = true := by
        cases hcs : userCanSign
        · exact absurd hSigU (hSignGate hcs)
        · rfl
      have hEvCl : ev = .closedFlat := hClEv hCl₂
      obtain ⟨_, _, _, _, _, hCap2Zero⟩ := hCl₂
      subst hCanTrue
      refine Or.inr ⟨rfl, c₂, es ++ [⟨c₁, c₂, signers, ev⟩], hCh', ?_, by rw [← hSum', hCap2Zero]; rfl⟩
      rw [List.map_append, List.map_cons, List.map_nil, hEvCl]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · exact Or.inr hClosed

/-- **HEADLINE P12: NON-TAUTOLOGICAL BOUNDED ACTIVE-USER EQUITY LEDGER
    (`p12_bounded_active_user_ledger`)**:
    Over ANY multi-transaction `PercolatorBoundedTrace` (`tick`, `externalTx`, `targetTx`,
    `inboundCpi`, `matcherTx` — ALL 24 compiled opcodes + arbitrary external Op 23 matchers
    under `CpiPolicy`, ZERO `hMatcherLaw`, ZERO `hNoDup`, ZERO `allLegsEmpty`):
    - Either `pKey` remains active (`ActiveUserLedgerInv df u pKey cₙ`) and there exists a
      contiguous chain `es : List BoundedTraceEntry` satisfying `BoundedLedgerChain` (where
      EVERY entry carries concrete compiled bounds via `BoundedEventValid` and obeys
      `BoundedEventAllowedFor userCanSign`) whose `traceNetDelta` telescopes to exact
      `chainPflTotalCap cₙ pKey - chainPflTotalCap c₀ pKey`,
    - Or (`userCanSign = true` ONLY!) `u` signed a flat `closeAccount` (`.closedFlat ∈ es.map ev`)
      bringing collateral to `0` with exact ledger telescoping `(0 : Int) - chainPflTotalCap c₀ pKey = traceNetDelta pKey es`. -/
theorem p12_bounded_active_user_ledger
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u pKey : Pubkey} (userCanSign : Bool) {c₀ cₙ : Chain}
    (hSignGate : userCanSign = false → ¬ allowedSigners u ∧ ∀ k, allowedInboundPdas k → k ≠ u)
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hInv₀ : ActiveUserLedgerInv df u pKey c₀)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    BoundedLedgerTracePost df u pKey userCanSign c₀ cₙ := by
  have hExtNotVault : ∀ signers, ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers → df.vaultPdaKey ∉ signers :=
    fun signers hS hv => (hS df.vaultPdaKey hv).elim (fun h => h.2 tcb.vaultPdaIsOffCurve) (fun h => hInboundNeVault df.vaultPdaKey h.1 rfl)
  have hExtSignGate : ∀ signers, ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers → userCanSign = false → u ∉ signers :=
    fun signers hS hF hu => let ⟨hNA, hNI⟩ := hSignGate hF; (hS u hu).elim (fun h => hNA h.1) (fun h => hNI u h.1 rfl)
  have hExecStep : ∀ (c1 : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray),
      ActiveUserLedgerInv df u pKey c1 → df.vaultPdaKey ∉ signers → AgaveTxBounds c1 metas signers ix →
      BoundedStepPost df u pKey c1 (executeChainTxn c1 df.percProgId Program.dispatch metas signers ix) signers :=
    fun c1 metas signers ix hInv1 hVaultNotSig hBounds => by
      unfold executeChainTxn; dsimp only
      cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c1 metas signers ix df.percProgId) with
      | err _ _ =>
          exact ⟨hInv1.1, hInv1.2.1, Or.inl hInv1.2.2, .noop, Or.inl rfl, fun hCl => (activePfl_not_closed hInv1.2.2 hCl).elim⟩
      | ok v sPost =>
          cases v
          exact targetTx_bounded_ledger_step df tcb c1 metas signers ix sPost hVaultNotSig hBounds hInv1 hDisp
  induction hTr with
  | refl => exact Or.inl ⟨hInv₀, [], BoundedLedgerChain.nil c₀, by simp [traceNetDelta]⟩
  | @step c1 c2 _ hStep ih =>
      cases hStep with
      | tick _ hAccts =>
          exact boundedLedgerTracePost_step_of_boundedStepPost (signers := []) (fun _ h => by cases h) ih fun hInv₁ => by
            obtain ⟨dA, vA, hVt, hDA, hVA, hDO, hDS, hDM, hDV, hVI, hVO, hVD, hVN⟩ := hInv₁.1
            obtain ⟨pA, hPA, hPO, hPS, hPM, hPD, hPOw⟩ := hInv₁.2.2
            have hAct₂ : ChainActivePflOk df u pKey c2 := ⟨pA, by rw [hAccts]; exact hPA, hPO, hPS, hPM, hPD, hPOw⟩
            exact ⟨⟨dA, vA, hVt, by rw [hAccts]; exact hDA, by rw [hAccts]; exact hVA, hDO, hDS, hDM, hDV, hVI, hVO, hVD, hVN⟩,
              fun k a hA => hInv₁.2.1 k a (by rw [← hAccts]; exact hA),
              Or.inl hAct₂, .noop, Or.inl (by unfold Chain.acctOrEmpty; rw [hAccts]), fun hCl => (activePfl_not_closed hAct₂ hCl).elim⟩
      | externalTx hProgOwned hNoFakeProg hSplAuth _ =>
          exact boundedLedgerTracePost_step_of_boundedStepPost (signers := []) (fun _ h => by cases h) ih fun hInv₁ => by
            obtain ⟨dA, vA, hVt, hDA, hVA, hDO, hDS, hDM, hDV, hVI, hVO, hVD, hVN⟩ := hInv₁.1
            obtain ⟨dLam', _, hDA'⟩ := hProgOwned df.dexKey dA hDA hDO
            obtain ⟨vA', hVA', hVI', _, hVO', hVD', _, hVN', _⟩ := hSplAuth df.vaultTokKey vA hVA hVI
              (by rw [hVO]; exact Or.inl ⟨tcb.vaultPdaIsOffCurve, rfl⟩) (Or.inl hVD)
            have hV₂ : ChainVaultMetaOk df c2 :=
              ⟨{ dA with lamports := dLam' }, vA', hVt, hDA', hVA', hDO, hDS, hDM, hDV, hVI', hVO'.trans hVO, hVD'.trans hVD, hVN'.trans hVN⟩
            have hRew₂ : ChainDexMktRewBpsLe df c2 := fun k a2 hA2 hOwn2 hSz2 hMag2 => by
              by_cases hEx : ∃ a1, c1.accts k = some a1 ∧ a1.owner = df.percProgId
              · obtain ⟨a1, hA1, hO1⟩ := hEx
                obtain ⟨lam', _, hEq2⟩ := hProgOwned k a1 hA1 hO1
                rw [hEq2] at hA2; cases hA2; exact hInv₁.2.1 k a1 hA1 hO1 hSz2 hMag2
              · have hZ := hNoFakeProg k a2 (fun a1 hA1 hO1 => hEx ⟨a1, hA1, hO1⟩) hA2 hOwn2
                have hMag0 : byteArrayReadU32 a2.data MktOff.magic.toNat = 0 := by
                  unfold byteArrayReadU32; have h4 : MktOff.magic.toNat = 0 := rfl; rw [h4]
                  have hSz4 : 4 ≤ a2.data.size := by rw [hSz2]; decide
                  rw [hZ 0 (by omega), hZ 1 (by omega), hZ 2 (by omega), hZ 3 (by omega)]; rfl
                exact absurd (hMag0.symm.trans hMag2) (by decide)
            obtain ⟨pA, hPA, hPO, hPS, hPM, hPD, hPOw⟩ := hInv₁.2.2
            obtain ⟨pLam', _, hPA'⟩ := hProgOwned pKey pA hPA hPO
            have hAct₂ : ChainActivePflOk df u pKey c2 := ⟨{ pA with lamports := pLam' }, hPA', hPO, hPS, hPM, hPD, hPOw⟩
            exact ⟨hV₂, hRew₂, Or.inl hAct₂, .noop, Or.inl (by unfold Chain.acctOrEmpty; rw [hPA', hPA]), fun hCl => (activePfl_not_closed hAct₂ hCl).elim⟩
      | targetTx metas signers ix hSign hBounds =>
          exact boundedLedgerTracePost_step_of_boundedStepPost
            (fun hF hu => (hSignGate hF).1 (hSign u hu).1) ih
            (fun hInv1 => hExecStep c1 metas signers ix hInv1 (offCurve_not_in_signers tcb.vaultPdaIsOffCurve (fun k hk => (hSign k hk).2)) hBounds)
      | inboundCpi metas signers ix hSign hBounds =>
          exact boundedLedgerTracePost_step_of_boundedStepPost (hExtSignGate signers hSign) ih
            (fun hInv1 => hExecStep c1 metas signers ix hInv1 (hExtNotVault signers hSign) hBounds)
      | matcherTx metas signers ix hCpi hPol hOp23 hSign hBounds =>
          exact boundedLedgerTracePost_step_of_boundedStepPost (hExtSignGate signers hSign) ih fun hInv1 => by
            unfold executeChainTxnWithCpi; dsimp only
            cases hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c1 metas signers ix df.percProgId hCpi) with
            | err _ _ =>
                exact ⟨hInv1.1, hInv1.2.1, Or.inl hInv1.2.2, .noop, Or.inl rfl, fun hCl => (activePfl_not_closed hInv1.2.2 hCl).elim⟩
            | ok v sPost =>
                cases v
                have hOp23Call : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c1 metas signers ix df.percProgId hCpi) = .ok () sPost := by
                  unfold Program.dispatch at hDisp
                  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k0⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
                  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
                  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hop, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
                  have h0' := parseIxOnly_withCpi_b c1 metas signers ix df.percProgId hCpi h0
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
                exact matcherTx_bounded_ledger_step df c1 metas signers ix hCpi sPost hPol hBounds hInv1 hOp23Call

/-- **P12 Non-Signing Specialization (`p12_nonsigning_bounded_active_user_ledger`)**:
    When `u` never signs (`¬ allowedSigners u ∧ ∀ k, allowedInboundPdas k → k ≠ u`),
    `pKey` remains permanently active (`ActiveUserLedgerInv df u pKey cₙ`), and EVERY
    step in the contiguous `BoundedLedgerChain` satisfies `BoundedEventAllowedFor false`
    (forbidding `.withdraw`, `.signedTrade`, `.matcherTrade true _ _`, and `.closedFlat`)! -/
theorem p12_nonsigning_bounded_active_user_ledger
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u pKey : Pubkey} {c₀ cₙ : Chain}
    (hNotAllowed : ¬ allowedSigners u)
    (hInboundNeU : ∀ k, allowedInboundPdas k → k ≠ u)
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hInv₀ : ActiveUserLedgerInv df u pKey c₀)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ActiveUserLedgerInv df u pKey cₙ ∧
    ∃ es : List BoundedTraceEntry,
      BoundedLedgerChain df u pKey false c₀ cₙ es ∧
      (chainPflTotalCap cₙ pKey : Int) - (chainPflTotalCap c₀ pKey : Int) = traceNetDelta pKey es := by
  rcases p12_bounded_active_user_ledger df tcb false (fun _ => ⟨hNotAllowed, hInboundNeU⟩) hInboundNeVault hInv₀ hTr with hOk | ⟨hAbs, _⟩
  · exact hOk
  · exact absurd hAbs (by decide)

/-- **HEADLINE P10: "NO ONE TRADES FOR YOU" (`p10_nonsigning_position_change_only_abcd`)**:
    When user `u` never signs (`¬ allowedSigners u ∧ ∀ k, allowedInboundPdas k → k ≠ u`),
    across ANY multi-transaction `PercolatorBoundedTrace` (`tick`, `externalTx`, `targetTx`,
    `inboundCpi`, `matcherTx`), there exists a contiguous `BoundedLedgerChain` `es` from
    `c₀` to `cₙ` with exact telescoping `traceNetDelta` such that for EVERY step `e ∈ es`:
    1. **Position/Leg-Byte Attribution**: if ANY byte of ANY of the 8 leg slots `[144..976)`
       changed (`¬ chainPflAllLegsBytesEq e.cPre e.cPost pKey`), then `e.ev` MUST be one of:
       - **(a)** Opted-in LP matcher fill (`.matcherTrade false matcherCtxKey k` with
         `chainPflMatcherCtx e.cPre pKey = matcherCtxKey ≠ Pubkey.zero ∧ 1 ≤ k ≤ 8`),
       - **(b)** Active-market unhealthy liquidation (`.liquidation mktKey slotIdx liqFee` with
         `CompiledLiqTriggerAndFee`, `STATUS_ACTIVE`, P1 firewall, other 7 legs bit-identical),
       - **(c)** Cranked leg refresh or dead-side clearing (`.refreshLeg mktKey slotIdx` or
         `.clearDeadLeg mktKey slotIdx`, each obeying P1 firewall & other 7 legs bit-identical),
       - **(d)** Post-exit-window wind-down force-close or resolved-market claim
         (`.forceClosePair mktKey slotIdx` in `STATUS_WINDDOWN ∧ windDownSlot + exitWindow ≤ slot`
          or `.claimResolved mktKey slotIdx payout` in `STATUS_RESOLVED` with exact pro-rata `+payout`).
    2. **Capital-Decrease Attribution**: if `chainPflTotalCap e.cPost pKey < chainPflTotalCap e.cPre pKey`,
       then `e.ev` MUST be one of **(a)** LP matcher fill, **(b)** unhealthy liquidation,
       **(c)** refreshLeg / clearDeadLeg, or **(d)** post-exit-window forceClosePair —
       NEVER `.noop`, `.deposit`, `.withdraw`, `.signedTrade`, `.matcherTrade true _ _`,
       `.claimResolved` (strictly non-negative `+payout`), or `.closedFlat`! -/
theorem p10_nonsigning_position_change_only_abcd
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u pKey : Pubkey} {c₀ cₙ : Chain}
    (hNotAllowed : ¬ allowedSigners u)
    (hInboundNeU : ∀ k, allowedInboundPdas k → k ≠ u)
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hInv₀ : ActiveUserLedgerInv df u pKey c₀)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ActiveUserLedgerInv df u pKey cₙ ∧
    ∃ es : List BoundedTraceEntry,
      BoundedLedgerChain df u pKey false c₀ cₙ es ∧
      (chainPflTotalCap cₙ pKey : Int) - (chainPflTotalCap c₀ pKey : Int) = traceNetDelta pKey es ∧
      (∀ e ∈ es,
        (¬ chainPflAllLegsBytesEq e.cPre e.cPost pKey →
          (∃ matcherCtxKey k, e.ev = .matcherTrade false matcherCtxKey k ∧
            BoundedEventValid df u pKey e.signers e.cPre e.cPost (.matcherTrade false matcherCtxKey k)) ∨
          (∃ mktKey slotIdx liqFee, e.ev = .liquidation mktKey slotIdx liqFee ∧
            BoundedEventValid df u pKey e.signers e.cPre e.cPost (.liquidation mktKey slotIdx liqFee)) ∨
          (∃ mktKey slotIdx, e.ev = .refreshLeg mktKey slotIdx ∧
            BoundedEventValid df u pKey e.signers e.cPre e.cPost (.refreshLeg mktKey slotIdx)) ∨
          (∃ mktKey slotIdx, e.ev = .clearDeadLeg mktKey slotIdx ∧
            BoundedEventValid df u pKey e.signers e.cPre e.cPost (.clearDeadLeg mktKey slotIdx)) ∨
          (∃ mktKey slotIdx, e.ev = .forceClosePair mktKey slotIdx ∧
            BoundedEventValid df u pKey e.signers e.cPre e.cPost (.forceClosePair mktKey slotIdx)) ∨
          (∃ mktKey slotIdx payout, e.ev = .claimResolved mktKey slotIdx payout ∧
            BoundedEventValid df u pKey e.signers e.cPre e.cPost (.claimResolved mktKey slotIdx payout))) ∧
        (chainPflTotalCap e.cPost pKey < chainPflTotalCap e.cPre pKey →
          (∃ matcherCtxKey k, e.ev = .matcherTrade false matcherCtxKey k ∧
            BoundedEventValid df u pKey e.signers e.cPre e.cPost (.matcherTrade false matcherCtxKey k)) ∨
          (∃ mktKey slotIdx liqFee, e.ev = .liquidation mktKey slotIdx liqFee ∧
            BoundedEventValid df u pKey e.signers e.cPre e.cPost (.liquidation mktKey slotIdx liqFee)) ∨
          (∃ mktKey slotIdx, e.ev = .refreshLeg mktKey slotIdx ∧
            BoundedEventValid df u pKey e.signers e.cPre e.cPost (.refreshLeg mktKey slotIdx)) ∨
          (∃ mktKey slotIdx, e.ev = .clearDeadLeg mktKey slotIdx ∧
            BoundedEventValid df u pKey e.signers e.cPre e.cPost (.clearDeadLeg mktKey slotIdx)) ∨
          (∃ mktKey slotIdx, e.ev = .forceClosePair mktKey slotIdx ∧
            BoundedEventValid df u pKey e.signers e.cPre e.cPost (.forceClosePair mktKey slotIdx)))) := by
  obtain ⟨hInvN, es, hCh, hSum⟩ := p12_nonsigning_bounded_active_user_ledger df tcb hNotAllowed hInboundNeU hInboundNeVault hInv₀ hTr
  refine ⟨hInvN, es, hCh, hSum, fun e he => ?_⟩
  obtain ⟨hValid, hAllow⟩ := boundedLedgerChain_entries_valid hCh e he
  cases hEv : e.ev with
  | noop =>
      rw [hEv] at hValid
      exact ⟨fun hNe => (hNe (boundedEventValid_noop_legs_eq hValid)).elim,
             fun hLt => by have hEq := boundedEventValid_noop_cap_eq hValid; omega⟩
  | deposit amt =>
      rw [hEv] at hValid
      exact ⟨fun hNe => (hNe hValid.2.2).elim, fun hLt => by have := hValid.2.1; omega⟩
  | withdraw amt =>
      rw [hEv] at hAllow; exact absurd hAllow.1 (by decide)
  | refreshLeg mktKey slotIdx =>
      rw [hEv] at hValid
      exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨mktKey, slotIdx, rfl, hValid⟩)),
             fun _ => Or.inr (Or.inr (Or.inl ⟨mktKey, slotIdx, rfl, hValid⟩))⟩
  | signedTrade mktKey =>
      rw [hEv] at hAllow; dsimp [BoundedEventAllowedFor] at hAllow; exact absurd hAllow (by decide)
  | matcherTrade isTaker matcherCtxKey k =>
      rw [hEv] at hValid hAllow
      cases isTaker with
      | true => rcases hAllow with h1 | h2 <;> exact absurd (by assumption) (by decide)
      | false =>
          exact ⟨fun _ => Or.inl ⟨matcherCtxKey, k, rfl, hValid⟩,
                 fun _ => Or.inl ⟨matcherCtxKey, k, rfl, hValid⟩⟩
  | liquidation mktKey slotIdx liqFee =>
      rw [hEv] at hValid
      exact ⟨fun _ => Or.inr (Or.inl ⟨mktKey, slotIdx, liqFee, rfl, hValid⟩),
             fun _ => Or.inr (Or.inl ⟨mktKey, slotIdx, liqFee, rfl, hValid⟩)⟩
  | clearDeadLeg mktKey slotIdx =>
      rw [hEv] at hValid
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨mktKey, slotIdx, rfl, hValid⟩))),
             fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨mktKey, slotIdx, rfl, hValid⟩)))⟩
  | forceClosePair mktKey slotIdx =>
      rw [hEv] at hValid
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mktKey, slotIdx, rfl, hValid⟩)))),
             fun _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨mktKey, slotIdx, rfl, hValid⟩)))⟩
  | claimResolved mktKey slotIdx payout =>
      rw [hEv] at hValid
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mktKey, slotIdx, payout, rfl, hValid⟩)))),
             fun hLt => by have := hValid.2.2.2.2.2.1; omega⟩
  | closedFlat =>
      rw [hEv] at hAllow; dsimp [BoundedEventAllowedFor] at hAllow; exact absurd hAllow (by decide)

end Percolator.Verify.BoundedLedger
