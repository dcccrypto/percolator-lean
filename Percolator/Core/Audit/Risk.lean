import Percolator.Audit.ExitStep
import Percolator.Core.Audit.LiquidateDsl

/-!
# Percolator.Core.Audit.Risk

Generic B4 risk-gated leg operation schema (`RiskGatedLegOp`), portfolio health notions
(`HealthNotion`, `PortfolioHealthy`), and initial-margin gates (`PortfolioHeaderImOk`,
`PortfolioImOk`) over REAL compiled `Percolator.Core.dispatch` (`percolator-lean#332`).

- `HealthNotion` parameterizes per-leg vs portfolio-wide health (`percolator-lean#265`).
- `PortfolioHealthy` gives the per-leg settled-equity check (for `.perLeg`, matching
  `LiquidateRejectsHealthyOrStale`) and a proposed target-leg-independent settled-equity vs
  maintenance-margin check (for `.portfolio`, no compiled correspondence proof yet).
- `PortfolioHeaderImOk` / `PortfolioImOk` capture the initial-margin gate with unrealized gains
  excluded (Op 7). Opening trades on Ops 11 / 23 may count funded sibling gains (`#342`).
- `RiskGatedLegOp` captures `P.ok ↔ Auth ∧ Fresh ∧ Gate health ∧ SplPre eff` under `Pre`, where
  success implies the relation `Post` on the committed accounts, failure rolls back exactly, and
  `DupViolates` / short-account transactions are rejected (without `LocalTxSetup`). `Post` is a
  relation: the schema does not claim a unique committed-account map.
-/

set_option autoImplicit false

namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Audit

/-! ### 1. Health Granularity & Target-Leg-Independent Portfolio Health -/

/-- Health evaluation granularity (`percolator-lean#265`, `#332` B4):
    - `perLeg`: per-leg settled equity vs maintenance margin (with sibling leg credit/locks).
      The liquidation corollary in `RiskInstances` covers this notion.
    - `portfolio`: PROPOSED target-leg-independent portfolio-wide settled equity vs portfolio MM,
      pending a compiled correspondence proof. -/
inductive HealthNotion where
  | perLeg
  | portfolio
  deriving DecidableEq, Repr

/-- Target-leg-independent settled-equity contribution of a single leg slot `l` at `(c, c.slot)`.
    Modeled on `Kernels.sumPortfolioEqLoop` (correspondence not proved):
    - open non-bankrupt leg (`side ≠ SIDE_FLAT ∧ bankruptMark = 0`): `lockedMm + creditedLegPnl`
    - open bankrupt-probed leg (`side ≠ SIDE_FLAT ∧ bankruptMark ≠ 0`): `0`
    - flat leg with pending gain (`side = SIDE_FLAT`): `creditedLegPnl`. -/
def legSettledDeltaNat (c : Chain) (l : Leg) : Nat :=
  if l.active = 0 then 0
  else
    let mk := Market.readBytes (c.acctOrEmpty l.market).data
    if l.side ≠ SIDE_FLAT then
      if l.bankruptMark ≠ 0 then 0
      else l.lockedMm.toNat + liqCreditedPnlNat mk l.posPnl c.slot
    else liqCreditedPnlNat mk l.posPnl c.slot

/-- Unrealized funding loss on an active open non-bankrupt leg `l` against `c` (`0` if `kSide ≥ entryK`). -/
def legFundingLossNat (c : Chain) (l : Leg) : Nat :=
  if l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.bankruptMark = 0 then
    let mk := Market.readBytes (c.acctOrEmpty l.market).data
    if liqKSide mk l < l.entryK then Nat.min (liqRawLossNat mk l) (2 ^ 64 - 1) else 0
  else 0

/-- Target-leg-independent gross settled equity of portfolio `pData` at `(c, c.slot)`:
    `capital + ∑ active legs legSettledDeltaNat`. -/
def portfolioSettledEquityNat (c : Chain) (pData : ByteArray) : Nat :=
  (PortfolioHeader.readBytes pData).capital.toNat +
    (List.range MAX_LEGS.toNat).foldl
      (fun acc k => acc + legSettledDeltaNat c (legAt pData k)) 0

/-- Total unrealized funding loss across all open non-bankrupt legs in `pData` against `c`. -/
def portfolioFundingLossNat (c : Chain) (pData : ByteArray) : Nat :=
  (List.range MAX_LEGS.toNat).foldl
    (fun acc k => acc + legFundingLossNat c (legAt pData k)) 0

/-- Total current-mark maintenance margin across all open legs in `pData` against `c`. -/
def portfolioMmAtMarksNat (c : Chain) (pData : ByteArray) : Nat :=
  (List.range MAX_LEGS.toNat).foldl
    (fun acc k =>
      let l := legAt pData k
      if l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT then
        let mk := Market.readBytes (c.acctOrEmpty l.market).data
        acc + liqLegMmNat mk l.side l.rawBasis
      else acc) 0

/-- Portfolio health predicate parameterized by `HealthNotion` (`percolator-lean#265`, `#332`):
    - `.portfolio`: PROPOSED (no compiled correspondence proof yet) target-leg-independent check
      `portfolioMmAtMarksNat + portfolioFundingLossNat ≤ portfolioSettledEquityNat`
    - `.perLeg`: every active open leg targeting `mkt` meets its settled-equity vs MM threshold
      (matching `LiquidateRejectsHealthyOrStale`), and no such leg is near bankrupt on its own
      (`liqNearBankrupt`, `#366`). -/
def PortfolioHealthy (h : HealthNotion) (c : Chain) (pData : ByteArray) (mkt : Pubkey) : Prop :=
  match h with
  | .portfolio =>
    portfolioMmAtMarksNat c pData + portfolioFundingLossNat c pData ≤ portfolioSettledEquityNat c pData
  | .perLeg =>
    let m0 := Market.readBytes (c.acctOrEmpty mkt).data
    let p0 := PortfolioHeader.readBytes pData
    ∀ j < MAX_LEGS.toNat,
      let l0 := legAt pData j
      let loss := if liqKSide m0 l0 < l0.entryK then Nat.min (liqRawLossNat m0 l0) (2 ^ 64 - 1) else 0
      l0.active ≠ 0 → l0.marketId = m0.marketId → l0.side ≠ SIDE_FLAT → 0 < l0.rawBasis →
      loss ≤ p0.capital.toNat + l0.lockedMm.toNat + l0.posPnl.toNat ∧
      liqLegMmNat m0 l0.side l0.rawBasis + liqOtherMmSumNat pData j ≤
        liqSettledEquityMinNat m0 p0 l0 + liqOtherLockSumNat pData j + liqOtherCredPnlSumNat c pData j ∧
      ¬ liqNearBankrupt (liqSettledEquityMinNat m0 p0 l0) (liqLegMmNat m0 l0.side l0.rawBasis)

/-! ### 2. Initial-Margin Gate (`PortfolioImOk`, Unrealized Gains Excluded) -/

/-- Header-level initial-margin sufficiency (`totalIm ≤ capital + totalLockedMm`),
    excluding unrealized `posPnl`. Shared across Ops 7, 11, and 23. -/
def PortfolioHeaderImOk (p : PortfolioHeader) : Prop :=
  p.totalIm.toNat ≤ p.capital.toNat + p.totalLockedMm.toNat

/-- Full initial-margin gate at current marks (header IM + live `sumOpenExpIm` ≤ `capital + totalLockedMm`,
    unrealized gains excluded). -/
def PortfolioImOk (c : Chain) (pData : ByteArray) : Prop :=
  let p := PortfolioHeader.readBytes pData
  PortfolioHeaderImOk p ∧ sumOpenExpIm c pData ≤ p.capital.toNat + p.totalLockedMm.toNat

/-- Spec-level oracle helper: every active open leg in `pData` has a market in `trail` that is
    `STATUS_ACTIVE` and satisfies `mktOracleFresh` (oracle age) at `c.slot`.

    This is NOT the compiled withdrawal gate `checkAllLegsFreshLoop` (`requireLocked = true`), and
    that loop does not check market status or oracle age. This predicate in turn does not give
    same-slot `lastRefreshSlot`, `entryK = kSide` funding sync, the post-oracle flag,
    `bankruptMark = 0`, `lockedMm ≥ cachedMm`, or cached MM/IM coherence. -/
def PortfolioOpenLegsOracleFresh (c : Chain) (pData : ByteArray) (trail : List TxAccMeta) : Prop :=
  ∀ j < MAX_LEGS.toNat,
    let l := legAt pData j
    isOpenLeg l = true →
    ∃ mktMeta ∈ trail,
      mktMeta.key = l.market ∧
      let mk := Market.readBytes (c.acctOrEmpty l.market).data
      mk.status = STATUS_ACTIVE ∧ mktOracleFresh mk c.slot

/-- Strictly reducing trade check on an open leg with positive basis: either a full close
    (inactive or flat, with zero post-trade basis), or an active same-side leg with smaller basis. -/
def LegStrictlyReduces (lPre lPost : Leg) : Prop :=
  lPre.active ≠ 0 ∧ lPre.side ≠ SIDE_FLAT ∧ 0 < lPre.rawBasis ∧
  ((lPost.rawBasis = 0 ∧ (lPost.active = 0 ∨ lPost.side = SIDE_FLAT)) ∨
    (lPost.active ≠ 0 ∧ lPost.side = lPre.side ∧ lPost.rawBasis < lPre.rawBasis))

/-! ### 3. Generic B4 Schema: `RiskGatedLegOp` -/

/-- Generic risk-gated leg operation specification (`percolator-lean#332` B4) over a compiled
    `ProgramDispatch`:
    1. On every `PrefixWithDup n roles` tx with opcode `op` and mode matching `modeOk`, inside
       `Pre`: `P.ok ↔ Auth ∧ Fresh ∧ Gate health ∧ SplPre eff`. `Pre` is an instance-supplied
       domain restriction that may include assumptions the program never checks, so the
       equivalence says nothing about rejections outside `Pre`. Success implies the
       relation `Post` on `(P.run ...).accts` (not necessarily a unique account map), and failure
       rolls back to exactly `c.accts`.
    2. On every `AgaveTxBounds` tx with `DupViolates roles ms`: reject with `c.accts` unchanged.
    3. On every `AgaveTxBounds` tx with `ms.length < n`: reject with `c.accts` unchanged. -/
def RiskGatedLegOp {n : Nat} (P : ProgramDispatch) (op : UInt8) (modeOk : ByteArray → Prop)
    (roles : Fin n → DupRole) (health : HealthNotion)
    (Pre : Query.Inputs (Fin n) → Scope → Chain → Prop)
    (Auth : Query.Inputs (Fin n) → Scope → Chain → Prop)
    (Fresh : Query.Inputs (Fin n) → Scope → Chain → Prop)
    (Gate : HealthNotion → Query.Inputs (Fin n) → Scope → Chain → Prop)
    (eff : Option (SplEffectSpec n))
    (Post : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct) → Prop) : Prop :=
  (∀ c pid ms sg ix (S : PrefixWithDup n roles c ms sg ix pid),
    0 < ix.size → byteArrayRead ix 0 = op → modeOk ix →
    let idx := resolvedSlotIdx roles ms S.lenLe
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let cond := Auth x s c ∧ Fresh x s c ∧ Gate health x s c ∧ SplPre eff x c
    Pre x s c →
    (P.ok c pid ms sg ix = true ↔ cond) ∧
    (P.ok c pid ms sg ix = false ↔ ¬ cond) ∧
    (¬ cond → (P.run c pid ms sg ix).accts = c.accts) ∧
    (cond → Post x s c (P.run c pid ms sg ix).accts)) ∧
  (∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = op → modeOk ix →
    DupViolates roles ms →
    P.ok c pid ms sg ix = false ∧ (P.run c pid ms sg ix).accts = c.accts) ∧
  (∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = op → modeOk ix →
    ms.length < n →
    P.ok c pid ms sg ix = false ∧ (P.run c pid ms sg ix).accts = c.accts)

/-- Any passing transaction under `RiskGatedLegOp` satisfies `PrefixWithDup n roles`. -/
theorem RiskGatedLegOp.prefix_of_ok {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {modeOk : ByteArray → Prop} {roles : Fin n → DupRole} {health : HealthNotion}
    {Pre Auth Fresh : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {Gate : HealthNotion → Query.Inputs (Fin n) → Scope → Chain → Prop}
    {eff : Option (SplEffectSpec n)}
    {Post : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct) → Prop}
    (h : RiskGatedLegOp P op modeOk roles health Pre Auth Fresh Gate eff Post)
    (hwf : DupRole.WellFormed roles)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hMode : modeOk ix) (hOk : P.ok c pid ms sg ix = true) :
    PrefixWithDup n roles c ms sg ix pid := by
  have hLen : n ≤ ms.length := Nat.le_of_not_lt fun short => by
    rw [(h.2.2 c pid ms sg ix hB hPos hOp hMode short).1] at hOk
    cases hOk
  refine ⟨hB, hLen, (rolesAccept_or_dupViolates hwf hLen).resolve_right fun dup => ?_⟩
  rw [(h.2.1 c pid ms sg ix hB hPos hOp hMode dup).1] at hOk
  cases hOk

/-- Backward (`mp`) read-off from `RiskGatedLegOp`: a passing transaction implies
    `Auth ∧ Fresh ∧ Gate health ∧ SplPre eff` and postcondition `Post`. -/
theorem RiskGatedLegOp.mp_of_ok {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {modeOk : ByteArray → Prop} {roles : Fin n → DupRole} {health : HealthNotion}
    {Pre Auth Fresh : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {Gate : HealthNotion → Query.Inputs (Fin n) → Scope → Chain → Prop}
    {eff : Option (SplEffectSpec n)}
    {Post : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct) → Prop}
    (h : RiskGatedLegOp P op modeOk roles health Pre Auth Fresh Gate eff Post)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : PrefixWithDup n roles c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op) (hMode : modeOk ix)
    (hPre : Pre (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) ⟨pid, ms, sg⟩ c)
    (hOk : P.ok c pid ms sg ix = true) :
    let x := Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)
    let s : Scope := ⟨pid, ms, sg⟩
    (Auth x s c ∧ Fresh x s c ∧ Gate health x s c ∧ SplPre eff x c) ∧
    Post x s c (P.run c pid ms sg ix).accts := by
  have hS := h.1 c pid ms sg ix S hPos hOp hMode hPre
  have hCond := hS.1.mp hOk
  exact ⟨hCond, hS.2.2.2 hCond⟩

/-- Forward (`mpr`) read-off from `RiskGatedLegOp`: `Auth ∧ Fresh ∧ Gate health ∧ SplPre eff`
    implies `P.ok = true` and postcondition `Post`. -/
theorem RiskGatedLegOp.mpr_of_gate {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {modeOk : ByteArray → Prop} {roles : Fin n → DupRole} {health : HealthNotion}
    {Pre Auth Fresh : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {Gate : HealthNotion → Query.Inputs (Fin n) → Scope → Chain → Prop}
    {eff : Option (SplEffectSpec n)}
    {Post : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct) → Prop}
    (h : RiskGatedLegOp P op modeOk roles health Pre Auth Fresh Gate eff Post)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : PrefixWithDup n roles c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op) (hMode : modeOk ix)
    (hPre : Pre (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) ⟨pid, ms, sg⟩ c)
    (hCond :
      let x := Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)
      let s : Scope := ⟨pid, ms, sg⟩
      Auth x s c ∧ Fresh x s c ∧ Gate health x s c ∧ SplPre eff x c) :
    let x := Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)
    let s : Scope := ⟨pid, ms, sg⟩
    P.ok c pid ms sg ix = true ∧ Post x s c (P.run c pid ms sg ix).accts := by
  have hS := h.1 c pid ms sg ix S hPos hOp hMode hPre
  exact ⟨hS.1.mpr hCond, hS.2.2.2 hCond⟩

/-- When `modeOk` is trivial and `Post` is deterministic `accts = Eff x s c`, `RiskGatedLegOp`
    is an `ExitStepIff` instance with `Enabled := Auth ∧ Fresh ∧ Gate health`. -/
theorem RiskGatedLegOp.toExitStepIff {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} {health : HealthNotion}
    {Pre Auth Fresh : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {Gate : HealthNotion → Query.Inputs (Fin n) → Scope → Chain → Prop}
    {eff : Option (SplEffectSpec n)}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (h : RiskGatedLegOp P op (fun _ => True) roles health Pre Auth Fresh Gate eff
      (fun x s c accts => accts = Eff x s c)) :
    ExitStepIff P op roles Pre
      (fun x s c => Auth x s c ∧ Fresh x s c ∧ Gate health x s c) eff Eff := by
  refine ⟨fun c pid ms sg ix S hPos hOp hPre => ?_, ?_, ?_⟩
  · simpa only [and_assoc] using h.1 c pid ms sg ix S hPos hOp trivial hPre
  · exact fun c pid ms sg ix hB hPos hOp hDup => h.2.1 c pid ms sg ix hB hPos hOp trivial hDup
  · exact fun c pid ms sg ix hB hPos hOp hShort => h.2.2 c pid ms sg ix hB hPos hOp trivial hShort

/-- Lift any `ExitStepIff` instance into `RiskGatedLegOp` with trivial `modeOk` and exact
    `accts = Eff x s c` postcondition. -/
theorem RiskGatedLegOp.ofExitStepIff {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} (health : HealthNotion)
    {Pre Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {eff : Option (SplEffectSpec n)}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (h : ExitStepIff P op roles Pre Enabled eff Eff) :
    RiskGatedLegOp P op (fun _ => True) roles health Pre
      Enabled (fun _ _ _ => True) (fun _ _ _ _ => True) eff
      (fun x s c accts => accts = Eff x s c) := by
  refine ⟨fun c pid ms sg ix S hPos hOp _ hPre => ?_, ?_, ?_⟩
  · simpa only [true_and] using h.1 c pid ms sg ix S hPos hOp hPre
  · exact fun c pid ms sg ix hB hPos hOp _ hDup => h.2.1 c pid ms sg ix hB hPos hOp hDup
  · exact fun c pid ms sg ix hB hPos hOp _ hShort => h.2.2 c pid ms sg ix hB hPos hOp hShort

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Core.Audit."

end Percolator.Core.Audit
