import LeanSVM.Verify.ExitViewAuto
/-
  Percolator.Verify.TypedChainComposition
  Typed `AccountDb` / `ChainTrace` composition over the compiled `Percolator.Core.dispatch` / `entrypoint`.
-/
import Percolator.Core.Dispatch
import Percolator.Verify.TypedToken2022Guard
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.ScopedPda
import LeanSVM.Verify.TypedMath
namespace Percolator.Verify.TypedChainComposition
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.MathAuto Percolator
open LeanSVM.Verify.ScopedPda Percolator.Verify.TypedToken2022Guard

/-! ## 1. Dispatch-level structure of `Percolator.Core.dispatch` -/
inductive LiveOp where
  | initDex | createMarket | updateOracle | initPortfolio
  | depositCollateral | withdrawCollateral | depositInsurance | withdrawInsurance
  | refreshLeg | trade | liquidate | clearDeadLeg
  | startWindDown | resolveMarket | claimResolved | closeAccount
  | claimReward | setPortfolioMatcher | tradeWithMatcher | depositBuffer | withdrawBuffer
  deriving DecidableEq
def LiveOp.code : LiveOp → UInt8
  | .initDex => IxOp.initDex | .createMarket => IxOp.createMarket
  | .updateOracle => IxOp.updateOracle | .initPortfolio => IxOp.initPortfolio
  | .depositCollateral => IxOp.depositCollateral | .withdrawCollateral => IxOp.withdrawCollateral
  | .depositInsurance => IxOp.depositInsurance | .withdrawInsurance => IxOp.withdrawInsurance
  | .refreshLeg => IxOp.refreshLeg | .trade => IxOp.trade
  | .liquidate => IxOp.liquidate | .clearDeadLeg => IxOp.clearDeadLeg
  | .startWindDown => IxOp.startWindDown | .resolveMarket => IxOp.resolveMarket
  | .claimResolved => IxOp.claimResolved | .closeAccount => IxOp.closeAccount
  | .claimReward => IxOp.claimReward | .setPortfolioMatcher => IxOp.setPortfolioMatcher
  | .tradeWithMatcher => IxOp.tradeWithMatcher | .depositBuffer => IxOp.depositBuffer
  | .withdrawBuffer => IxOp.withdrawBuffer

section Handlers
open Percolator.Core
def LiveOp.handler : LiveOp → Ptr → SolanaM Unit
  | .initDex => SimpleOps.handleInitDex | .createMarket => SimpleOps.handleCreateMarket
  | .updateOracle => SimpleOps.handleUpdateOracle | .initPortfolio => SimpleOps.handleInitPortfolio
  | .depositCollateral => VaultOps.handleDepositCollateral | .withdrawCollateral => VaultOps.handleWithdrawCollateral
  | .depositInsurance => VaultOps.handleDepositInsurance | .withdrawInsurance => VaultOps.handleWithdrawInsurance
  | .refreshLeg => Impl.handleRefreshLegDsl | .trade => Impl.handleTradeDsl
  | .liquidate => TradeAndLiqOps.handleLiquidate | .clearDeadLeg => TradeAndLiqOps.handleClearDeadLeg
  | .startWindDown => SimpleOps.handleStartWindDown | .resolveMarket => SimpleOps.handleResolveMarket
  | .claimResolved => TradeAndLiqOps.handleClaimResolved | .closeAccount => SimpleOps.handleCloseAccount
  | .claimReward => VaultOps.handleClaimReward | .setPortfolioMatcher => SimpleOps.handleSetPortfolioMatcher
  | .tradeWithMatcher => Impl.tradeWithMatcherEntry
  | .depositBuffer => VaultOps.handleDepositBuffer | .withdrawBuffer => VaultOps.handleWithdrawBuffer
/-- One ordered list drives the proof of routing and the check against Core's dispatcher. -/
def liveOps : List LiveOp :=
  [.initDex, .createMarket, .updateOracle, .initPortfolio, .depositCollateral, .withdrawCollateral,
   .depositInsurance, .withdrawInsurance, .refreshLeg, .trade, .liquidate, .clearDeadLeg, .startWindDown,
   .resolveMarket, .claimResolved, .closeAccount, .claimReward, .setPortfolioMatcher, .tradeWithMatcher,
   .depositBuffer, .withdrawBuffer]

def route (o : UInt8) (input : Ptr) : SolanaM Unit :=
  liveOps.foldr (fun op rest => if o == op.code then op.handler input else rest)
    (SolanaM.fail PErr.invalidInstruction)

theorem route_cases {o : UInt8} {input : Ptr} {s s' : SvmState}
    (h : route o input s = .ok () s') : ∃ op : LiveOp, o = op.code ∧ op.handler input s = .ok () s' := by
  unfold route at h
  generalize liveOps = ops at h
  induction ops with
  | nil => cases h
  | cons op ops ih =>
    rw [List.foldr_cons] at h
    split at h
    · exact ⟨op, beq_iff_eq.mp ‹_›, h⟩
    · exact ih h
/-- Deleted / unassigned instruction opcodes: `1`, `3`, `15`, `18`, `20`, and `op ≥ 26`. -/
def isDeadOp (op : UInt8) : Prop := op = 1 ∨ op = 3 ∨ op = 15 ∨ op = 18 ∨ op = 20 ∨ 26 ≤ op.toNat
/-- Exact P&L fixed-point denominator `POS_SCALE * K_SCALE = 10^10`. -/
def chainPnlDenom : Nat := POS_SCALE.toNat * K_SCALE.toNat
private theorem dead_beq_false (op c : UInt8) (hDead : isDeadOp op)
    (hc : c ≠ 1 ∧ c ≠ 3 ∧ c ≠ 15 ∧ c ≠ 18 ∧ c ≠ 20 ∧ c.toNat < 26) : (op == c) = false := by
  unfold isDeadOp at hDead
  grind
variable {input : Ptr} {s s1 : SvmState} {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
  (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
include hParse
/-- `Core.dispatch` is `route` applied to the first instruction-data byte. -/
theorem dispatch_eq_route (hLen : 1 ≤ ix.len.toNat) :
    Percolator.Core.dispatch input s = route (s.readU8 ix.ptr) input s := by
  cases PureM.parseIxOnly input s _ s1 hParse
  unfold Percolator.Core.dispatch
  simp only [Bind.bind, SolanaM.bind, hParse, require_succeeds _ _ s
    (decide_eq_true (le_iff_toNat.mpr hLen) : decide (ix.len ≥ 1) = true), loadU8, rawLoadU8, u64_add_0]
  rfl
theorem dispatch_invalid_opcodes_err (hLen : 1 ≤ ix.len.toNat) (hDead : isDeadOp (s.readU8 ix.ptr)) :
    Percolator.Core.dispatch input s = .err PErr.invalidInstruction s := by
  rw [dispatch_eq_route hParse hLen]
  unfold route
  generalize liveOps = ops
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have dead := dead_beq_false _ op.code hDead (by
      cases op
      all_goals decide)
    rw [List.foldr_cons, ite_eq_right (Bool.ne_true_of_eq_false dead)]
    exact ih
theorem entrypoint_invalid_opcodes_err (hLen : 1 ≤ ix.len.toNat) (hDead : isDeadOp (s.readU8 ix.ptr)) :
    Percolator.Core.entrypoint input s = (PErr.invalidInstruction, s) := by
  unfold Percolator.Core.entrypoint SolanaM.runEntry
  rw [dispatch_invalid_opcodes_err hParse hLen hDead]
  rfl
theorem dispatch_empty_ix_err (hEmpty : ¬ 1 ≤ ix.len.toNat) :
    Percolator.Core.dispatch input s = .err Err.invalidInstructionData s := by
  cases PureM.parseIxOnly input s _ s1 hParse
  unfold Percolator.Core.dispatch SolanaM.require
  simp only [Bind.bind, SolanaM.bind, hParse,
    (decide_eq_false fun h => hEmpty (le_iff_toNat.mp h) : decide (ix.len ≥ 1) = false)]
  rfl
theorem entrypoint_empty_ix_err (hEmpty : ¬ 1 ≤ ix.len.toNat) :
    Percolator.Core.entrypoint input s = (Err.invalidInstructionData, s) := by
  unfold Percolator.Core.entrypoint SolanaM.runEntry
  rw [dispatch_empty_ix_err hParse hEmpty]
  rfl
omit hParse
variable {s' : SvmState} (hOk : Percolator.Core.dispatch input s = .ok () s')
include hOk
theorem dispatch_ok_exists_op :
    ∃ op : LiveOp, ∃ (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s1 : SvmState),
      parseIxOnly input s = .ok (n, acc0, ix, progId) s1 ∧ 1 ≤ ix.len.toNat ∧
      s.readU8 ix.ptr = op.code ∧ op.handler input s = .ok () s' := by
  obtain ⟨⟨n, acc0, ix, progId⟩, s1, hP, hK⟩ := (bind_ok_iff ..).mp hOk
  cases PureM.parseIxOnly input s _ s1 hP
  obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hK
  have hLen := le_iff_toNat.mp (of_decide_eq_true ((require_ok_iff ..).mp hReq).1)
  obtain ⟨op, hH⟩ := route_cases (dispatch_eq_route hP hLen ▸ hOk)
  exact ⟨op, n, acc0, ix, progId, s, hP, hLen, hH⟩
theorem entrypoint_of_dispatch_ok : Percolator.Core.entrypoint input s = (0, s') := by
  unfold Percolator.Core.entrypoint SolanaM.runEntry
  rw [hOk]
theorem dispatch_cases :
    ∃ (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, acc0, ix, progId) s ∧ 1 ≤ ix.len.toNat ∧
      ∃ op : LiveOp, s.readU8 ix.ptr = op.code ∧ op.handler input s = .ok () s' := by
  obtain ⟨op, n, acc0, ix, progId, s1, hP, hLen, hCode, hH⟩ := dispatch_ok_exists_op hOk
  cases PureM.parseIxOnly input s _ s1 hP
  exact ⟨n, acc0, ix, progId, hP, hLen, op, hCode, hH⟩

end Handlers
def LiveOp.isOutflow : LiveOp → Bool
  | .withdrawCollateral | .withdrawInsurance | .liquidate | .claimReward | .withdrawBuffer => true
  | _ => false
theorem LiveOp.isOutflow_iff (o : LiveOp) :
    o.isOutflow = true ↔ (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25) := by
  cases o
  all_goals simp only [LiveOp.isOutflow, LiveOp.code]
  all_goals decide

/-! ## 2. Account database, typed readers, canonical global invariant -/
abbrev AccountDb := Chain
def dexOf (a : ChainAcct) : Dex := Dex.readBytes a.data
def mktOf (a : ChainAcct) : Market := Market.readBytes a.data
def pflOf (a : ChainAcct) : PortfolioHeader := PortfolioHeader.readBytes a.data
def legOf (a : ChainAcct) (j : Nat) : Leg := portfolioLayout.readSlotBytes a.data j
def IsDexAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = Dex.size.toNat ∧ (dexOf a).magic = MAGIC_DEX
def IsMktAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = Market.size.toNat ∧ (mktOf a).magic = MAGIC_MARKET
def IsPflAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = portfolioLayout.totalSize.toNat ∧ (pflOf a).magic = MAGIC_PORTFOLIO
def IsRetiredAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ 4 ≤ a.data.size ∧ byteArrayReadU32 a.data 0 = MAGIC_CLOSED
def legSum (f : Leg → UInt64) (a : ChainAcct) : Nat :=
  ((List.range MAX_LEGS.toNat).map fun j =>
    if (legOf a j).active = 0 then 0 else (f (legOf a j)).toNat).sum
def LegFlatZero (l : Leg) : Prop :=
  l.active = 0 ∨ l.side = SIDE_FLAT →
    l.cachedMm = 0 ∧ l.cachedIm = 0 ∧ l.lockedMm = 0
def PflFlatZero (a : ChainAcct) : Prop :=
  ∀ j : Nat, j < MAX_LEGS.toNat → LegFlatZero (legOf a j)
def PflMmExact (a : ChainAcct) : Prop := (pflOf a).totalLockedMm.toNat = legSum Leg.lockedMm a
def PflMarginExact (a : ChainAcct) : Prop :=
  (pflOf a).totalMm.toNat = legSum Leg.cachedMm a ∧
  (pflOf a).totalIm.toNat = legSum Leg.cachedIm a ∧
  PflFlatZero a
def DexBucketsConserved (d : Dex) : Prop :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat
def MktGlobalInv (m : Market) : Prop :=
  m.adlLong ≤ ADL_ONE ∧ m.adlShort ≤ ADL_ONE ∧ m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
  (m.realizedPool = 0 ∨ m.insFronted = 0) ∧ (m.maxFrontBps = 0 → m.insFronted = 0) ∧
  (m.status = STATUS_RESOLVED → m.resolvedNum.toNat ≤ m.resolvedDen.toNat)
def mktAuthKeys (m : Market) : Pubkey × Pubkey × Pubkey × Pubkey :=
  (m.oracleAuth, m.insuranceAuth, m.bufferAuth, m.rewardRecipient)
structure MarketRules where
  marketId : UInt64
  imBps : UInt64
  mmBps : UInt64
  liqFeeBps : UInt64
  tradeFeeBps : UInt64
  maxMoveBps : UInt64
  maxOi : UInt64
  minMm : UInt64
  fundingCfg : UInt64
  maxStaleness : UInt64
  maxFrontBps : UInt16
  deriving DecidableEq
def marketRules (m : Market) : MarketRules :=
  ⟨m.marketId, m.imBps, m.mmBps, m.liqFeeBps, m.tradeFeeBps, m.maxMoveBps, m.maxOi, m.minMm, m.fundingCfg,
   m.maxStaleness, m.maxFrontBps⟩
def mktFrozenFields (m : Market) : (Pubkey × Pubkey × Pubkey × Pubkey) × MarketRules :=
  (mktAuthKeys m, marketRules m)
/-- The custody invariant is independent of which token program validates the vault account. -/
def CustodyInv (token : ChainAcct → Prop) (progId vaultKey : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ dA vA : ChainAcct,
    db.accts dexKey = some dA ∧ IsDexAcct progId dA ∧ (dexOf dA).vaultPda = vaultKey ∧
    DexBucketsConserved (dexOf dA) ∧
    db.accts vaultKey = some vA ∧ token vA ∧ vA.splMint = (dexOf dA).quoteMint ∧
    vA.splOwner = vaultKey ∧ vA.splDelegateOpt = 0 ∧ vA.splCloseAuthOpt = 0 ∧
    (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat ∧
    (∀ k a, db.accts k = some a → IsMktAcct progId a → (mktOf a).dex = dexKey → MktGlobalInv (mktOf a)) ∧
    (∀ k a, db.accts k = some a → IsPflAcct progId a → (pflOf a).dex = dexKey →
      PflMmExact a ∧ PflMarginExact a)
abbrev TypedChainGlobalInvAt := CustodyInv ChainAcct.isInitSplTokenV1
def TypedChainGlobalInv (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ progId vaultKey, TypedChainGlobalInvAt progId vaultKey db dexKey
theorem TypedChainGlobalInvAt.toInv {progId vaultKey : Pubkey} {db : AccountDb} {dexKey : Pubkey}
    (h : TypedChainGlobalInvAt progId vaultKey db dexKey) : TypedChainGlobalInv db dexKey := ⟨progId, vaultKey, h⟩
/-- Rules and authority keys stay fixed on the indicated account lifetimes. -/
def AuthFrozen (progId dexKey : Pubkey) (c c' : AccountDb) (kept : Pubkey → Prop) : Prop :=
  (∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
    ∃ dA', c'.accts dexKey = some dA' ∧ IsDexAcct progId dA' ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧ (dexOf dA').vaultPda = (dexOf dA).vaultPda) ∧
  (∀ k, kept k → ∀ a, c.accts k = some a → IsMktAcct progId a → (mktOf a).dex = dexKey →
    ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct progId a' ∧ (mktOf a').dex = dexKey ∧ mktFrozenFields (mktOf a') = mktFrozenFields (mktOf a))
        ∨ IsRetiredAcct progId a')) ∧
  (∀ k, kept k → ∀ a, c.accts k = some a → IsRetiredAcct progId a →
    ∃ a', c'.accts k = some a' ∧ IsRetiredAcct progId a')
theorem AuthFrozen.refl (progId dexKey : Pubkey) (c : AccountDb) {kept : Pubkey → Prop} :
    AuthFrozen progId dexKey c c kept :=
  ⟨fun dA h hl => ⟨dA, h, hl, rfl, rfl⟩,
   fun _ _ a h hl hd => ⟨a, h, Or.inl ⟨hl, hd, rfl⟩⟩, fun _ _ a h hr => ⟨a, h, hr⟩⟩
theorem AuthFrozen.trans {progId dexKey : Pubkey} {c1 c2 c3 : AccountDb}
    {first next kept : Pubkey → Prop}
    (h12 : AuthFrozen progId dexKey c1 c2 first) (h23 : AuthFrozen progId dexKey c2 c3 next)
    (both : ∀ k, kept k → first k ∧ next k) :
    AuthFrozen progId dexKey c1 c3 kept := by
  obtain ⟨d12, m12, r12⟩ := h12
  obtain ⟨d23, m23, r23⟩ := h23
  refine ⟨fun dA h hl => let ⟨dA2, h2, hl2, q2, v2⟩ := d12 dA h hl
      let ⟨dA3, h3, hl3, q3, v3⟩ := d23 dA2 h2 hl2
      ⟨dA3, h3, hl3, q3.trans q2, v3.trans v2⟩,
    fun k live a h hl hd => ?_, fun k live a h hr => let ⟨a2, h2, hr2⟩ := r12 k (both k live).1 a h hr
      r23 k (both k live).2 a2 h2 hr2⟩
  obtain ⟨a2, h2, ⟨hl2, hd2, hk2⟩ | hr2⟩ := m12 k (both k live).1 a h hl hd
  · obtain ⟨a3, h3, ⟨hl3, hd3, hk3⟩ | hr3⟩ := m23 k (both k live).2 a2 h2 hl2 hd2
    · exact ⟨a3, h3, Or.inl ⟨hl3, hd3, hk3.trans hk2⟩⟩
    · exact ⟨a3, h3, Or.inr hr3⟩
  · exact (r23 k (both k live).2 a2 h2 hr2).imp fun a3 ⟨h3, hr3⟩ => ⟨h3, Or.inr hr3⟩

/-! ## 3. Typed world, ledger, and the per-handler obligation interface -/
structure TypedWorld where
  progId : Pubkey
  dexKey : Pubkey
  vaultKey : Pubkey
  vaultBump : UInt8
  allowedSigners : Pubkey → Prop
  allowedInboundPdas : Pubkey → Prop
  hVaultOff : ConcreteIsOffCurvePda vaultKey
  hVaultNotInbound : ¬ allowedInboundPdas vaultKey
  hVaultDerived :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump) (pubkeyToBytes progId) = pubkeyToBytes vaultKey
  vaultSeedDomain : List UInt8 → Prop
  hVaultInDomain : vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump)
  hVaultUnique : DomainScopedPdaUnique vaultSeedDomain progId (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump) vaultKey
  hProgNe2022 : progId ≠ splToken2022ProgId := by decide
private def concreteProg : Pubkey :=
  ⟨0xb55f5e3b772a42c8, 0x5d82d5f182e146ac, 0x25340da87efba508, 0x8841710d49c28c81⟩
private def concreteDex : Pubkey :=
  ⟨0x0823a4f28e304056, 0x1bf61654845aaecf, 0x429f5d344de7e108, 0xc1cccc89e4875975⟩
private def concreteVault : Pubkey :=
  ⟨0x183fed3ae2bf6450, 0x641fb5f7dbfe1023, 0x09593df0d4f04807, 0x5b4ab1d17608477e⟩
private def concreteVaultSeeds (bump : UInt8) : List UInt8 := pda3SeedsBytes TAG_DEX_VAULT concreteDex bump
private theorem concreteVault_valid :
    pdaDerive (concreteVaultSeeds 255) (pubkeyToBytes concreteProg) = pubkeyToBytes concreteVault ∧
    ConcreteIsOffCurvePda concreteVault :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)
private def concreteBumpCheck (bump : UInt8) : Bool :=
  bump == 255 || LeanSVM.Verify.createProgramAddress (concreteVaultSeeds bump) concreteProg != concreteVault
private theorem concreteBumps_checked : (List.range 256).all (fun n => concreteBumpCheck (UInt8.ofNat n)) = true :=
  by decide +kernel
/-- The `ScopedPda` fixture's keys, with the domain extended to all 256 bumps of its DEX.
    The kernel checks the SHA-256 result for every bump in the domain. -/
def concreteTypedWorld : TypedWorld where
  progId := concreteProg
  dexKey := concreteDex
  vaultKey := concreteVault
  vaultBump := 255
  allowedSigners := fun k => k ≠ concreteVault
  allowedInboundPdas := fun k => k ≠ concreteVault
  hVaultOff := concreteVault_valid.2
  hVaultNotInbound := fun h => h rfl
  hVaultDerived := concreteVault_valid.1
  vaultSeedDomain := fun seeds => ∃ bump, seeds = concreteVaultSeeds bump
  hVaultInDomain := ⟨255, rfl⟩
  hVaultUnique := by
    rintro _ ⟨bump, rfl⟩ hDer
    have checked := List.all_eq_true.mp concreteBumps_checked bump.toNat (List.mem_range.mpr bump.toNat_lt)
    have hKey : LeanSVM.Verify.createProgramAddress (concreteVaultSeeds bump) concreteProg = concreteVault := by
      unfold LeanSVM.Verify.createProgramAddress
      rw [← pdaDerive_eq_createProgramAddressBytes, hDer, bytesToPubkey_pubkeyToBytes]
    exact congrArg concreteVaultSeeds (by simpa [concreteBumpCheck, hKey] using checked)
  hProgNe2022 := by decide
theorem concreteTypedWorld_vault_ne_dex : concreteTypedWorld.vaultKey ≠ concreteTypedWorld.dexKey := by decide
namespace TypedWorld
variable (w : TypedWorld)
abbrev isOffCurve (_w : TypedWorld) : IsOffCurvePda := ConcreteIsOffCurvePda
theorem vaultPdaTargetSeedUnique (otherKey : Pubkey) (otherBump : UInt8)
    (hDomain : w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump))
    (hEq : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes w.progId) =
           pubkeyToBytes w.vaultKey) :
    otherKey = w.dexKey ∧ otherBump = w.vaultBump :=
  (pda3_domain_scoped_unique w.hVaultUnique hDomain hEq).2
/-- The DEX in slot zero supplies the seed key in each compiled vault outflow.
    Covering its bumps lets the wire proofs use the seed recovered from the signed CPI. -/
def VaultSeedScope (o : LiveOp) (metas : List TxAccMeta) : Prop :=
  o.isOutflow = true → ∀ (hi : 0 < metas.length) (bump : UInt8),
    w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT (metas[0]'hi).key bump)
/-- Funding is checked against the input ledger. New accounts may start empty. -/
structure StepScope (o : LiveOp) (c : AccountDb) (metas : List TxAccMeta) : Prop where
  funds : ExitViewAuto.TransferFunds c metas
  seed : w.VaultSeedScope o metas
/-- Scope for the successful dispatch of the serialized instruction. -/
def TxVaultScope (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) : Prop :=
  ∀ (o : LiveOp) (post : SvmState), byteArrayRead ix 0 = o.code →
    Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post →
    w.StepScope o c metas
theorem vaultKey_not_mem_signers {signers : List Pubkey}
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers) :
    w.vaultKey ∉ signers := fun hMem =>
  (hSig w.vaultKey hMem).elim (fun h => h.2 w.hVaultOff) fun h => w.hVaultNotInbound h.1
abbrev Step : AccountDb → AccountDb → List Pubkey → Prop :=
  ProgramAgaveStep w.progId Percolator.Core.dispatch w.isOffCurve (fun k => k = w.vaultKey)
    w.allowedSigners w.allowedInboundPdas (fun _ => True)
abbrev AgaveTrace : AccountDb → AccountDb → Prop :=
  ProgramAgaveTrace w.progId Percolator.Core.dispatch w.isOffCurve (fun k => k = w.vaultKey)
    w.allowedSigners w.allowedInboundPdas (fun _ => True)
abbrev Inv (c : AccountDb) : Prop := TypedChainGlobalInvAt w.progId w.vaultKey c w.dexKey
abbrev Frozen (c c' : AccountDb) : Prop :=
  AuthFrozen w.progId w.dexKey c c' (fun k => c'.accts k ≠ none)
/-- A deletion ends the old lifetime even if a later transaction reuses the address. -/
abbrev FrozenAlong {α : Type} (post : α → AccountDb) (log : List α) (c c' : AccountDb) : Prop :=
  AuthFrozen w.progId w.dexKey c c' (fun k => ∀ r ∈ log, (post r).accts k ≠ none)
theorem frozen_snoc {α : Type} {post : α → AccountDb} {log : List α} {r : α} {c x : AccountDb}
    (first : w.FrozenAlong post log c x) (next : w.Frozen x (post r)) :
    w.FrozenAlong post (log ++ [r]) c (post r) :=
  first.trans next fun k keep => ⟨fun a h => keep a (List.mem_append_left _ h), keep r (by simp)⟩
def vaultBal (c : AccountDb) : Nat := (dexOf (c.acctOrEmpty w.dexKey)).vaultBalance.toNat
def splBal (c : AccountDb) : Nat := (c.acctOrEmpty w.vaultKey).splAmount.toNat
def liabilities (c : AccountDb) : Nat :=
  let d := dexOf (c.acctOrEmpty w.dexKey)
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat + d.totalRewards.toNat + d.totalBuffer.toNat
end TypedWorld
theorem concreteTypedWorld_vaultSeedScope {o : LiveOp} {first : TxAccMeta} {rest : List TxAccMeta}
    (hKey : first.key = concreteTypedWorld.dexKey) : concreteTypedWorld.VaultSeedScope o (first :: rest) :=
  fun _ _ bump => ⟨bump, congrArg (pda3SeedsBytes TAG_DEX_VAULT · bump) hKey⟩
inductive StepKind where | idle | live (o : LiveOp)
def StepKind.isOutflow : StepKind → Bool | .idle => false | .live o => o.isOutflow
def StepFacts (w : TypedWorld) (k : StepKind) (c c' : AccountDb) : Prop :=
  w.Inv c' ∧ w.Frozen c c' ∧ w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧
  (k.isOutflow = false → w.splBal c ≤ w.splBal c')
/-- One transaction boundary shared by all Core handler postconditions. -/
def HandlerPost (w : TypedWorld) (o : LiveOp)
    (Q : List TxAccMeta → List Pubkey → ByteArray → AccountDb → AccountDb → Prop) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    Token2022NoOwnerEscalation w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    w.StepScope o c metas → Q metas signers ix c (commitTx c metas signers sPost)
theorem HandlerPost.map {w : TypedWorld} {o : LiveOp} {P Q} (h : HandlerPost w o P)
    (f : ∀ ms sg ix c t, P ms sg ix c t → Q ms sg ix c t) : HandlerPost w o Q :=
  fun _ _ _ _ _ _ b inv pol esc sig run scope => f _ _ _ _ _ (h _ _ _ _ _ _ b inv pol esc sig run scope)
def HandlerPres (w : TypedWorld) (o : LiveOp) : Prop :=
  HandlerPost w o fun _ _ _ => StepFacts w (.live o)
structure WaveHandlers (w : TypedWorld) : Prop where
  get : ∀ o, HandlerPres w o

/-! ## 4. Environment steps (`tick`, `externalTx`) preserve everything outright -/
private theorem magic_zero_of_allZero {a : ChainAcct}
    (hZ : ∀ i, i < a.data.size → byteArrayRead a.data i = 0) : byteArrayReadU32 a.data 0 = 0 := by
  have hb : ∀ j : Nat, byteArrayRead a.data j = 0 := fun j =>
    if hj : j < a.data.size then hZ j hj
    else by
      unfold byteArrayRead
      simp [hj]
  unfold byteArrayReadU32
  rw [hb 0, hb 1, hb 2, hb 3]
  decide
theorem ext_backtrack {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb} (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    {k : Pubkey} {a2 : ChainAcct} (h2 : c'.accts k = some a2) (hOwn2 : a2.owner = w.progId)
    (hMag : byteArrayReadU32 a2.data 0 ≠ 0) :
    ∃ a1 lam', c.accts k = some a1 ∧ a1.owner = w.progId ∧ a2 = { a1 with lamports := lam' } := by
  cases h1 : c.accts k with
  | none => exact absurd (magic_zero_of_allZero (hExt.assignZeroInit w.progId k a2 hNe.symm (Or.inl h1) h2 hOwn2)) hMag
  | some a1 =>
    by_cases hOwn1 : a1.owner = w.progId
    · obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hOwn1
      exact ⟨a1, lam', rfl, hOwn1, (Option.some.inj (hPost.symm.trans h2)).symm⟩
    · exact absurd (magic_zero_of_allZero (hExt.assignZeroInit w.progId k a2 hNe.symm
        (Or.inr ⟨a1, h1, hOwn1⟩) h2 hOwn2)) hMag
def VaultFrame (token : ChainAcct → Prop) (w : TypedWorld) (c c' : AccountDb) : Prop :=
  ∀ vA, c.accts w.vaultKey = some vA → token vA → vA.splOwner = w.vaultKey →
    vA.splDelegateOpt = 0 → vA.splCloseAuthOpt = 0 →
    ∃ vA', c'.accts w.vaultKey = some vA' ∧ token vA' ∧ vA'.splMint = vA.splMint ∧
      vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = vA.splDelegateOpt ∧
      vA'.splCloseAuthOpt = vA.splCloseAuthOpt ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat

/-- Other programs may change Core lamports. They cannot forge initialized Core accounts,
    change their data or debit the protected vault. The final clause depends on the token program. -/
def CustodyFrame (token : ChainAcct → Prop) (w : TypedWorld) (c c' : AccountDb) : Prop :=
  (∀ k a, c.accts k = some a → a.owner = w.progId → ∃ lam', c'.accts k = some { a with lamports := lam' }) ∧
  (∀ k a', c'.accts k = some a' → a'.owner = w.progId → byteArrayReadU32 a'.data 0 ≠ 0 →
    ∃ a lam', c.accts k = some a ∧ a' = { a with lamports := lam' }) ∧
  VaultFrame token w c c'

theorem CustodyFrame.of_external {token : ChainAcct → Prop} {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb}
    (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    (vault : VaultFrame token w c c') : CustodyFrame token w c c' := by
  refine ⟨fun k a h ow => ?_, fun k a' h ow mag => ?_, vault⟩
  · obtain ⟨lam', -, h'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h ow
    exact ⟨lam', h'⟩
  · obtain ⟨a, lam', h1, -, e⟩ := ext_backtrack hNe hExt h ow mag
    exact ⟨a, lam', h1, e⟩

theorem CustodyFrame.external_v1 {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb} (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
    CustodyFrame ChainAcct.isInitSplTokenV1 w c c' := by
  refine .of_external hNe hExt fun vA hV hVi hOwn hDel hCls => ?_
  obtain ⟨vA', hV', hVi', hMint', hOwn', hDel', -, hCls', -, hAmt⟩ :=
      (agaveExternalIxStep_to_agaveExternalEffects hNe hExt).2.2.1 w.vaultKey vA hV hVi
        (Or.inl ⟨hOwn ▸ w.hVaultOff, hOwn⟩) (Or.inl hDel) (Or.inl hCls)
  exact ⟨vA', hV', hVi', hMint', hOwn', hDel', hCls', hAmt⟩

/-- Transport the full invariant and both balance comparisons through one frame. -/
theorem CustodyFrame.preserve {token : ChainAcct → Prop} {w : TypedWorld} {c c' : AccountDb}
    (frame : CustodyFrame token w c c') (inv : CustodyInv token w.progId w.vaultKey c w.dexKey) :
    CustodyInv token w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' ∧
    w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧ w.splBal c ≤ w.splBal c' := by
  obtain ⟨keep, back, vault⟩ := frame
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hCls, hBack, hMk, hPf⟩ := inv
  obtain ⟨lamD, hD'⟩ := keep w.dexKey dA hD hDl.1
  obtain ⟨vA', hV', hVi', hMint', hOwn', hDel', hCls', hAmt⟩ := vault vA hV hVi hOwn hDel hCls
  have balance : w.splBal c ≤ w.splBal c' := by
    simpa only [TypedWorld.splBal, AgaveAuto.acctOrEmpty_eq_of_lookup hV,
      AgaveAuto.acctOrEmpty_eq_of_lookup hV'] using hAmt
  have ledger : w.vaultBal c' = w.vaultBal c := by
    unfold TypedWorld.vaultBal
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hD', AgaveAuto.acctOrEmpty_eq_of_lookup hD]
    rfl
  refine ⟨⟨{ dA with lamports := lamD }, vA', hD', hDl, hVk, hBk, hV', hVi', hMint'.trans hMint,
      hOwn'.trans hOwn, hDel'.trans hDel, hCls'.trans hCls, Nat.le_trans hBack hAmt,
      fun k a2 h2 hl hd => ?_, fun k a2 h2 hl hd => ?_⟩,
    ⟨fun _ h _ => ?_, fun k _ a h hl hd => ?_, fun k _ a h hr => ?_⟩, ledger ▸ Nat.add_le_add_right balance _, balance⟩
  · obtain ⟨a1, _, h1, rfl⟩ := back k a2 h2 hl.1 fun h =>
      absurd (hl.2.2.symm.trans h) (show MAGIC_MARKET ≠ 0 by decide)
    exact hMk k a1 h1 hl hd
  · obtain ⟨a1, _, h1, rfl⟩ := back k a2 h2 hl.1 fun h =>
      absurd (hl.2.2.symm.trans h) (show MAGIC_PORTFOLIO ≠ 0 by decide)
    exact hPf k a1 h1 hl hd
  · rw [hD] at h
    cases h
    exact ⟨_, hD', hDl, rfl, rfl⟩
  · obtain ⟨_, h'⟩ := keep k a h hl.1
    exact ⟨_, h', Or.inl ⟨hl, hd, rfl⟩⟩
  · obtain ⟨_, h'⟩ := keep k a h hr.1
    exact ⟨_, h', hr⟩

theorem stepFacts_of_accts_eq {w : TypedWorld} {c c' : AccountDb} (hAccts : c'.accts = c.accts)
    (hInv : w.Inv c) : StepFacts w .idle c c' := by
  unfold StepFacts TypedWorld.Inv TypedChainGlobalInvAt CustodyInv TypedWorld.Frozen AuthFrozen TypedWorld.splBal
    TypedWorld.vaultBal Chain.acctOrEmpty
  rw [hAccts]
  exact ⟨hInv, AuthFrozen.refl _ _ c, Nat.le_refl _, fun _ => Nat.le_refl _⟩
theorem stepFacts_of_external {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb}
    (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    (hInv : w.Inv c) : StepFacts w .idle c c' := by
  obtain ⟨inv, frozen, ledger, balance⟩ := (CustodyFrame.external_v1 hNe hExt).preserve hInv
  exact ⟨inv, frozen, ledger, fun _ => balance⟩

/-! ## 5. Typed chain steps and the labelled multi-transaction trace -/
inductive TypedChainStep (w : TypedWorld) : StepKind → AccountDb → AccountDb → Prop where
  | tick {c c' : AccountDb} (hAccts : c'.accts = c.accts) : TypedChainStep w .idle c c'
  | external {c c' : AccountDb} (ext : Pubkey) (hNe : ext ≠ w.progId)
      (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
      TypedChainStep w .idle c c'
  | failed (c : AccountDb) : TypedChainStep w .idle c c
  | live (o : LiveOp) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (sPost : SvmState)
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
      (h22 : Token2022NoOwnerEscalation w.progId hCpi)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
      (hScope : w.StepScope o c metas) :
      TypedChainStep w (.live o) c (commitTx c metas signers sPost)
/-- A successful `Core.dispatch` on a serialized transaction ran the handler of its first instruction byte. -/
theorem routeOK {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (run : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ o : LiveOp, byteArrayRead ix 0 = o.code ∧
      o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post := by
  obtain ⟨op, _, _, slice, _, _, hParse, hLen, hCode, hH⟩ := dispatch_ok_exists_op run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix pid hCpi hB
  have hSlice : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8, UInt64.ofNat ix.size⟩ :=
    congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (hParse.symm.trans valid.parseIxOnly_valid)).1
  subst slice
  have hFit : 0 < ix.size := Nat.lt_of_lt_of_le hLen (Nat.mod_le ..)
  have hByte := ChainLiveness.serializeTx_ix_readU8 c metas signers ix pid hB 0 hFit
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hByte
  exact ⟨op, hByte.symm.trans hCode, hH⟩
theorem typed_of_exec (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.TxVaultScope c metas signers ix hCpi) :
    ∃ k, TypedChainStep w k c (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi) := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) with
  | err _ _ => exact ⟨.idle, .failed c⟩
  | ok u sPost =>
    obtain ⟨op, hCode, hH⟩ := routeOK hB hR
    exact ⟨_, .live op c metas signers ix hCpi sPost hB hPol h22 hSign hH (hScope op _ hCode hR)⟩
/-- Scope certificates for the individual steps of a raw Agave trace. -/
inductive VaultScopedStep (w : TypedWorld) : {c c' : AccountDb} → {sg : List Pubkey} → w.Step c c' sg → Prop where
  | tick {c c' : AccountDb} (hSlot) (hAccts) :
      VaultScopedStep w (ProgramAgaveStep.tick (c := c) (c' := c') hSlot hAccts)
  | external {c c' : AccountDb} (ext hNe) (hExt) :
      VaultScopedStep w (ProgramAgaveStep.externalTx (c := c) (c' := c') ext hNe hExt)
  | targetTx {c metas sg ix} (hB) (hSign) (scope : w.TxVaultScope c metas sg ix defaultCpiHandler) :
      VaultScopedStep w (ProgramAgaveStep.targetTx c metas sg ix hB hSign)
  | inboundCpi {c metas sg ix} (hB) (hSign) (scope : w.TxVaultScope c metas sg ix defaultCpiHandler) :
      VaultScopedStep w (ProgramAgaveStep.inboundCpi c metas sg ix hB hSign)
  | matcherTx {c metas sg ix hCpi} (hPol) (h22 : Token2022NoOwnerEscalation w.progId hCpi) (hGuard hB hSign)
      (scope : w.TxVaultScope c metas sg ix hCpi) :
      VaultScopedStep w (ProgramAgaveStep.matcherTx c metas sg ix hCpi hPol hGuard hB hSign)
theorem VaultScopedStep.typed {w : TypedWorld} {c c' : AccountDb} {sg : List Pubkey}
    {h : w.Step c c' sg} (scope : VaultScopedStep w h) : ∃ k, TypedChainStep w k c c' := by
  cases scope with
  | tick _ hAccts => exact ⟨.idle, .tick hAccts⟩
  | external ext hNe hExt => exact ⟨.idle, .external ext hNe hExt⟩
  | targetTx hB hSign hScope =>
    exact typed_of_exec w hB (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (defaultCpiHandler_token2022NoOwnerEscalation _) (fun k hk => Or.inl (hSign k hk)) hScope
  | inboundCpi hB hSign hScope =>
    exact typed_of_exec w hB (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (defaultCpiHandler_token2022NoOwnerEscalation _) hSign hScope
  | matcherTx hPol h22 _ hB hSign hScope => exact typed_of_exec w hB hPol h22 hSign hScope
/-- The outflow seed domain covers the transaction slots along this Agave execution. -/
inductive VaultScopedTrace (w : TypedWorld) : {c c' : AccountDb} → w.AgaveTrace c c' → Prop where
  | refl (c : AccountDb) : VaultScopedTrace w (ProgramAgaveTrace.refl c)
  | step {c0 c1 c2 : AccountDb} {sg : List Pubkey} {tr : w.AgaveTrace c0 c1} {h : w.Step c1 c2 sg}
      (pre : VaultScopedTrace w tr) (scope : VaultScopedStep w h) :
      VaultScopedTrace w (ProgramAgaveTrace.step tr h)
theorem TypedChainStep.facts {w : TypedWorld} (H : WaveHandlers w) {k : StepKind}
    {c c' : AccountDb} (h : TypedChainStep w k c c') (hInv : w.Inv c) : StepFacts w k c c' := by
  cases h with
  | tick hAccts => exact stepFacts_of_accts_eq hAccts hInv
  | external ext hNe hExt => exact stepFacts_of_external hNe hExt hInv
  | failed => exact stepFacts_of_accts_eq rfl hInv
  | live o c metas signers ix hCpi sPost hB hPol h22 hSign hRun hScope =>
    exact H.get o c metas signers ix hCpi sPost hB hInv hPol h22 hSign hRun hScope
structure StepRec where
  kind : StepKind
  pre : AccountDb
  post : AccountDb
inductive TypedChainTrace (w : TypedWorld) : List StepRec → AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : TypedChainTrace w [] c c
  | step {log : List StepRec} {c0 c1 c2 : AccountDb} {k : StepKind}
      (tr : TypedChainTrace w log c0 c1) (h : TypedChainStep w k c1 c2) :
      TypedChainTrace w (log ++ [⟨k, c1, c2⟩]) c0 c2
theorem TypedChainTrace.of_programAgaveTrace {w : TypedWorld} {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} (h : VaultScopedTrace w tr) :
    ∃ log, TypedChainTrace w log c0 cN := by
  induction h with
  | refl => exact ⟨[], .refl _⟩
  | step _ hs ih => exact ih.elim fun _ htr => hs.typed.elim fun _ hk => ⟨_, htr.step hk⟩
theorem typedChainTrace_facts {w : TypedWorld} (H : WaveHandlers w) {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.FrozenAlong StepRec.post log c0 cN ∧ (∀ r ∈ log, w.Inv r.pre ∧ StepFacts w r.kind r.pre r.post) ∧
    w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 := by
  induction tr with
  | refl => exact ⟨h0, AuthFrozen.refl _ _ _, fun _ hr => absurd hr (List.not_mem_nil), Nat.le_refl _⟩
  | step _ h ih =>
    obtain ⟨hI, hF, hL, hS⟩ := ih h0
    have hf := h.facts H hI
    obtain ⟨hI', hF', hS', _⟩ := id hf
    exact ⟨hI', w.frozen_snoc hF hF', by grind, by omega⟩

/-! ## 6. Top-level protocol security theorems -/
theorem TypedWorld.inv_ledger {w : TypedWorld} {c : AccountDb} (h : w.Inv c) :
    w.liabilities c = w.vaultBal c ∧ w.vaultBal c ≤ w.splBal c := by
  obtain ⟨dA, vA, hD, _, _, hBk, hV, _, _, _, _, _, hBack, _, _⟩ := h
  unfold TypedWorld.liabilities TypedWorld.vaultBal TypedWorld.splBal
  exact AgaveAuto.acctOrEmpty_eq_of_lookup hD ▸ AgaveAuto.acctOrEmpty_eq_of_lookup hV ▸ ⟨hBk, hBack⟩
theorem typedChainTrace_preserves_globalInv {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.FrozenAlong StepRec.post log c0 cN :=
  (typedChainTrace_facts H tr h0).elim fun hI h => ⟨hI, hI.toInv, h.1⟩
theorem programAgaveTrace_preserves_globalInv {w : TypedWorld} (H : WaveHandlers w) {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} (hScope : VaultScopedTrace w tr) (h0 : w.Inv c0) :
    w.Inv cN ∧ ∃ log, TypedChainTrace w log c0 cN ∧ w.FrozenAlong StepRec.post log c0 cN :=
  let ⟨log, htr⟩ := TypedChainTrace.of_programAgaveTrace hScope
  let h := typedChainTrace_preserves_globalInv H htr h0
  ⟨h.1, log, htr, h.2.2⟩
theorem typedChainTrace_vault_never_insolvent {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 :=
  (typedChainTrace_facts H tr h0).elim fun hI h => ⟨(TypedWorld.inv_ledger hI).1, (TypedWorld.inv_ledger hI).2, h.2.2⟩
theorem typedChainTrace_no_unauthorized_outflow {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
      ∃ o : LiveOp, r.kind = .live o ∧ (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25) := by
  intro r hr hlt
  have hF := ((typedChainTrace_facts H tr h0).2.2.1 r hr).2.2.2.2
  cases hk : r.kind
  all_goals grind [StepKind.isOutflow, LiveOp.isOutflow_iff]
theorem typedChainTrace_steps {w : TypedWorld} {log : List StepRec} {c0 cN : AccountDb}
    (tr : TypedChainTrace w log c0 cN) : ∀ r ∈ log, TypedChainStep w r.kind r.pre r.post := by
  induction tr with grind
theorem typedChainTrace_forall_steps {w : TypedWorld} (H : WaveHandlers w)
    {P : StepKind → AccountDb → AccountDb → Prop}
    (hP : ∀ k c c', w.Inv c → TypedChainStep w k c c' → P k c c')
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, P r.kind r.pre r.post := fun r hr =>
  hP _ _ _ ((typedChainTrace_facts H tr h0).2.2.1 r hr).1 (typedChainTrace_steps tr r hr)

/-! ### Closed ledger (`bounty_not_claimable`) -/
def TypedWorld.recIn (w : TypedWorld) (r : StepRec) : Nat := w.splBal r.post - w.splBal r.pre
def TypedWorld.recAuth (w : TypedWorld) (r : StepRec) : Nat :=
  if r.kind.isOutflow then w.splBal r.pre - w.splBal r.post else 0
def TypedWorld.recUnauth (w : TypedWorld) (r : StepRec) : Nat :=
  if r.kind.isOutflow then 0 else w.splBal r.pre - w.splBal r.post
theorem typedChainTrace_ledger_telescopes {w : TypedWorld} {log : List StepRec}
    {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) :
    w.splBal cN + (log.map w.recAuth).sum + (log.map w.recUnauth).sum =
      w.splBal c0 + (log.map w.recIn).sum := by
  induction tr with
  | refl => simp
  | step _ _ ih =>
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, TypedWorld.recIn, TypedWorld.recAuth, TypedWorld.recUnauth] at ih ⊢
    split
    all_goals omega
theorem typedChainTrace_bounty_not_claimable {w : TypedWorld} (H : WaveHandlers w)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal cN + (log.map w.recAuth).sum + (log.map w.recUnauth).sum = w.splBal c0 + (log.map w.recIn).sum ∧
    (log.map w.recUnauth).sum = 0 ∧ (log.map w.recAuth).sum + w.vaultBal cN ≤ (log.map w.recIn).sum + w.vaultBal c0 ∧
    (w.vaultBal c0 = 0 → (log.map w.recAuth).sum + w.liabilities cN ≤ (log.map w.recIn).sum) := by
  obtain ⟨hI, _, hL, hS⟩ := typedChainTrace_facts H tr h0
  have hTel := typedChainTrace_ledger_telescopes tr
  have hO : ∀ r ∈ log, r.kind.isOutflow = false → w.splBal r.pre ≤ w.splBal r.post :=
    fun r hr => (hL r hr).2.2.2.2
  have hUn : (log.map w.recUnauth).sum = 0 :=
    List.sum_eq_zero_iff_forall_eq_nat.mpr (by grind [TypedWorld.recUnauth])
  have hLed := TypedWorld.inv_ledger hI
  exact ⟨hI, hLed.1, hLed.2, hTel, hUn, by omega, fun hz => by omega⟩
theorem late_floor_arith (I F S amt bps minted S' I' : Nat)
    (hCap : F * 10_000 ≤ (I + F) * bps) (hS : 0 < S)
    (hm : minted = mulDivNat amt S (I + F)) (hS' : S' = S + minted) (hI' : I' = I + amt) :
    F * 10_000 ≤ (I' + F) * bps ∧ (I' + F) * (10_000 - bps) ≤ I' * 10_000 ∧
    (I + F) * S' ≤ (I' + F) * S ∧ I * S' ≤ I' * S ∧
    (minted * (I + F) * (10_000 - bps)) / (10_000 * S) ≤ (minted * I') / S' := by
  subst hI' hS'
  have hMul : (I + F) * minted ≤ amt * S := by simpa only [hm, Nat.mul_comm] using mulDivNat_mul_le amt S (I + F)
  have hCap1 := Nat.le_trans hCap (Nat.mul_le_mul_right bps (by omega : I + F ≤ I + amt + F))
  have hFloor : (I + amt + F) * (10_000 - bps) ≤ (I + amt) * 10_000 := by
    rw [Nat.mul_sub]
    omega
  have hComb : (I + F) * (S + minted) ≤ (I + amt + F) * S := by
    simpa only [← hm, show I + F + amt = I + amt + F by omega] using share_deposit_nav_monotone amt (I + F) S
  have hCash : I * (S + minted) ≤ (I + amt) * S := by
    have := Nat.mul_le_mul_right minted (by omega : I ≤ I + F)
    rw [Nat.mul_add, Nat.add_mul]
    omega
  have h1 := Nat.mul_le_mul_left (minted * (10_000 - bps)) hComb
  have h2 := Nat.mul_le_mul_left (minted * S) hFloor
  have h3 := Nat.mul_le_mul_right (S + minted) (Nat.mul_div_le (minted * (I + F) * (10_000 - bps)) (10_000 * S))
  refine ⟨hCap1, hFloor, hComb, hCash, (Nat.le_div_iff_mul_le (by omega)).mpr
    (Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 10_000 * S))⟩
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at h1 h2 h3 ⊢
  omega

/-! ### Late-depositor insurance floor (`T11` / `ProRata`) wired into the trace -/
def InsDepositShape (w : TypedWorld) (c c' : AccountDb) : Prop :=
  ∀ k a a', c.accts k = some a → c'.accts k = some a' → IsMktAcct w.progId a →
    (mktOf a).dex = w.dexKey → IsMktAcct w.progId a' →
    ∃ amt : Nat, (mktOf a').insurance.toNat = (mktOf a).insurance.toNat + amt ∧
      (mktOf a').insFronted = (mktOf a).insFronted ∧ (mktOf a').maxFrontBps = (mktOf a).maxFrontBps
def HandlerInsDeposit (w : TypedWorld) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → ExitViewAuto.TransferFunds c metas → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    LiveOp.handler .depositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    InsDepositShape w c (commitTx c metas signers sPost)
def LateDepositorFloor (w : TypedWorld) (c c' : AccountDb) : Prop :=
  ∀ k a a', c.accts k = some a → c'.accts k = some a' → IsMktAcct w.progId a →
    (mktOf a).dex = w.dexKey → IsMktAcct w.progId a' →
    ∀ S : Nat, 0 < S →
    (mktOf a).insFronted.toNat * 10_000 ≤
      ((mktOf a).insurance.toNat + (mktOf a).insFronted.toNat) * (mktOf a).maxFrontBps.toNat →
    ∀ minted S' : Nat,
      minted = mulDivNat ((mktOf a').insurance.toNat - (mktOf a).insurance.toNat) S
        ((mktOf a).insurance.toNat + (mktOf a).insFronted.toNat) → S' = S + minted →
    let I := (mktOf a).insurance.toNat
    let F := (mktOf a).insFronted.toNat
    let I' := (mktOf a').insurance.toNat
    let bps := (mktOf a).maxFrontBps.toNat
    F * 10_000 ≤ (I' + F) * bps ∧ (I' + F) * (10_000 - bps) ≤ I' * 10_000 ∧
    (I + F) * S' ≤ (I' + F) * S ∧ I * S' ≤ I' * S ∧
    (minted * (I + F) * (10_000 - bps)) / (10_000 * S) ≤ (minted * I') / S'
theorem lateDepositorFloor_of_shape {w : TypedWorld} {c c' : AccountDb}
    (hShape : InsDepositShape w c c') : LateDepositorFloor w c c' := by
  intro k a a' hGet hGet' hL hD hL' S hS hCap minted S' hm hS'
  obtain ⟨amt, hI, _, _⟩ := hShape k a a' hGet hGet' hL hD hL'
  rw [show (mktOf a').insurance.toNat - (mktOf a).insurance.toNat = amt by omega] at hm
  exact late_floor_arith _ _ S amt _ minted S' _ hCap hS hm hS' hI
theorem typedChainTrace_late_depositor_ins_floor {w : TypedWorld} (H : WaveHandlers w)
    (hIns : HandlerInsDeposit w) {log : List StepRec} {c0 cN : AccountDb}
    (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, r.kind = .live .depositInsurance → LateDepositorFloor w r.pre r.post :=
  fun r hr hk => typedChainTrace_forall_steps H (P := fun k c c' => k = .live .depositInsurance →
    LateDepositorFloor w c c') (fun k c c' hInv hStep hk => by
      cases hStep with
      | live o c metas signers ix hCpi sPost hB hPol _ hSign hRun scope =>
        cases hk
        exact lateDepositorFloor_of_shape (hIns c metas signers ix hCpi sPost hB scope.funds hInv hPol hSign hRun)
      | _ => cases hk) tr h0 r hr hk

/-! ## 7. Non-saturation of the biased `K_side` index under an honest keeper -/
def kSideOf (m : Market) (side : UInt8) : Nat := if side == SIDE_LONG then m.kLong.toNat else m.kShort.toNat
def AllLegs (w : TypedWorld) (Q : Market → Leg → Prop) (c : AccountDb) : Prop :=
  ∀ k m, c.accts k = some m → IsMktAcct w.progId m → (mktOf m).dex = w.dexKey → (mktOf m).status = STATUS_ACTIVE →
    ∀ pk p j, c.accts pk = some p → IsPflAcct w.progId p → (pflOf p).dex = w.dexKey →
      j < MAX_LEGS.toNat → (legOf p j).active ≠ 0 → (legOf p j).market = k →
      (legOf p j).side ≠ SIDE_FLAT → 0 < (legOf p j).rawBasis.toNat → Q (mktOf m) (legOf p j)
def TypedNoSatLoss (w : TypedWorld) (c : AccountDb) : Prop :=
  AllLegs w (fun m l => kSideOf m l.side < l.entryK.toNat →
    l.rawBasis.toNat * (l.entryK.toNat - kSideOf m l.side) ≤ (UInt64.size - 1) * chainPnlDenom) c
theorem kUpdate64_move_le (k : UInt64) (isPos : Bool) (delta : UInt64) (hk : k.toNat ≤ K_MAX.toNat) :
    (kUpdate64 k isPos delta K_MAX).toNat ≤ K_MAX.toNat ∧
    k.toNat ≤ (kUpdate64 k isPos delta K_MAX).toNat + delta.toNat ∧
    (kUpdate64 k isPos delta K_MAX).toNat ≤ k.toNat + delta.toNat := by
  unfold kUpdate64
  cases isPos
  all_goals simp [kSubClamped64_toNat, kAddClamped64_toNat]
  all_goals omega
def kSeq (k0 : UInt64) (steps : List (Bool × UInt64)) : UInt64 :=
  steps.foldl (fun k s => kUpdate64 k s.1 s.2 K_MAX) k0
theorem kSeq_drift (δ : Nat) :
    ∀ (steps : List (Bool × UInt64)) (k0 : UInt64), k0.toNat ≤ K_MAX.toNat →
      (∀ s ∈ steps, s.2.toNat ≤ δ) →
      (kSeq k0 steps).toNat ≤ K_MAX.toNat ∧
      k0.toNat ≤ (kSeq k0 steps).toNat + steps.length * δ ∧
      (kSeq k0 steps).toNat ≤ k0.toNat + steps.length * δ
  | [], k0, hk, _ => ⟨hk, by simp [kSeq], by simp [kSeq]⟩
  | s :: t, k0, hk, hδ => by
    have hs := kUpdate64_move_le k0 s.1 s.2 hk
    have hsδ := hδ s (List.mem_cons_self ..)
    have ⟨r1, r2, r3⟩ := kSeq_drift δ t _ hs.1 (fun x hx => hδ x (List.mem_cons_of_mem _ hx))
    have hEq : kSeq k0 (s :: t) = kSeq (kUpdate64 k0 s.1 s.2 K_MAX) t := rfl
    rw [hEq, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact ⟨r1, by omega, by omega⟩
def TypedKDrift (w : TypedWorld) (B : Nat) : AccountDb → Prop :=
  AllLegs w fun m l => l.rawBasis.toNat ≤ MAX_OI.toNat ∧ l.entryK.toNat - kSideOf m l.side ≤ B
def TypedKRate (w : TypedWorld) (lag δ : Nat) : AccountDb → Prop :=
  AllLegs w fun m l => l.rawBasis.toNat ≤ MAX_OI.toNat ∧ l.entryK.toNat ≤ K_MAX.toNat ∧
    ∃ steps : List (Bool × UInt64), steps.length ≤ lag ∧ (∀ s ∈ steps, s.2.toNat ≤ δ) ∧
      kSideOf m l.side = (kSeq l.entryK steps).toNat
theorem noSatLoss_arith {rawB diff : Nat} (hRaw : rawB ≤ MAX_OI.toNat)
    (hDiff : diff ≤ MAX_PRICE.toNat * K_SCALE.toNat) : rawB * diff ≤ (UInt64.size - 1) * chainPnlDenom :=
  Nat.le_trans (Nat.mul_le_mul hRaw hDiff) (by decide)
theorem typedKDrift_noSatLoss {w : TypedWorld} {B : Nat} {c : AccountDb}
    (hB : B ≤ MAX_PRICE.toNat * K_SCALE.toNat) (h : TypedKDrift w B c) : TypedNoSatLoss w c :=
  fun k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw _ =>
    let ⟨hR, hD⟩ := h k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw
    noSatLoss_arith hR (Nat.le_trans hD hB)
theorem keeper_rate_noSatLoss {entryK : UInt64} {steps : List (Bool × UInt64)} {δ lag rawB : Nat}
    (hE : entryK.toNat ≤ K_MAX.toNat) (hδ : ∀ s ∈ steps, s.2.toNat ≤ δ)
    (hLen : steps.length ≤ lag) (hRate : lag * δ ≤ MAX_PRICE.toNat * K_SCALE.toNat) (hRaw : rawB ≤ MAX_OI.toNat) :
    rawB * (entryK.toNat - (kSeq entryK steps).toNat) ≤ (UInt64.size - 1) * chainPnlDenom := by
  have := kSeq_drift δ steps entryK hE hδ
  have := Nat.mul_le_mul_right δ hLen
  exact noSatLoss_arith hRaw (by omega)
theorem typedKRate_kDrift {w : TypedWorld} {lag δ : Nat} {c : AccountDb}
    (h : TypedKRate w lag δ c) : TypedKDrift w (lag * δ) c :=
  fun k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw => by
    obtain ⟨hR, hE, steps, hLen, hStep, hK⟩ := h k m hm hl hd hst pk p j hp hpl hpd hj hact hmk hside hraw
    have := kSeq_drift δ steps _ hE hStep
    have := Nat.mul_le_mul_right δ hLen
    exact ⟨hR, by
      rw [hK]
      omega⟩
def HandlerKRate (w : TypedWorld) (lag δ : Nat) (o : LiveOp) : Prop :=
  ∀ (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState),
    AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers →
    TypedKRate w lag δ c →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    TypedKRate w lag δ (commitTx c metas signers sPost)
theorem allLegs_of_accts_eq {w : TypedWorld} {Q : Market → Leg → Prop} {c c' : AccountDb}
    (hAccts : c'.accts = c.accts) (h : AllLegs w Q c) : AllLegs w Q c' :=
  fun k m hm hl hd hst pk p j hp => h k m (hAccts ▸ hm) hl hd hst pk p j (hAccts ▸ hp)
theorem allLegs_of_external {w : TypedWorld} {Q : Market → Leg → Prop} {ext : Pubkey} {c c' : AccountDb}
    (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    (h : AllLegs w Q c) : AllLegs w Q c' := by
  intro k m hm hl hd hst pk p j hp hpl hpd hj hact hmk' hside hraw
  obtain ⟨m1, _, h1m, _, rfl⟩ := ext_backtrack hNe hExt hm hl.1 fun h' => absurd (hl.2.2.symm.trans h') (by decide)
  obtain ⟨p1, _, h1p, _, rfl⟩ := ext_backtrack hNe hExt hp hpl.1 fun h' => absurd (hpl.2.2.symm.trans h') (by decide)
  exact h k m1 h1m hl hd hst pk p1 j h1p hpl hpd hj hact hmk' hside hraw
theorem typedChainTrace_noSatLoss_discharge {w : TypedWorld} (H : WaveHandlers w) {lag δ : Nat}
    (hKeep : ∀ o, HandlerKRate w lag δ o) (hRate : lag * δ ≤ MAX_PRICE.toNat * K_SCALE.toNat)
    {log : List StepRec} {c0 cN : AccountDb} (tr : TypedChainTrace w log c0 cN)
    (h0 : w.Inv c0) (hK0 : TypedKRate w lag δ c0) :
    TypedKRate w lag δ cN ∧ TypedNoSatLoss w cN := by
  suffices hS : TypedKRate w lag δ cN from ⟨hS, typedKDrift_noSatLoss hRate (typedKRate_kDrift hS)⟩
  induction tr with
  | refl => exact hK0
  | step tr' h ih =>
    have hK1 := ih h0 hK0
    cases h with
    | tick hAccts => exact allLegs_of_accts_eq hAccts hK1
    | external ext hNe hExt => exact allLegs_of_external hNe hExt hK1
    | failed => exact hK1
    | live o c metas signers ix hCpi sPost hB' hPol _ hSign hRun _ =>
      exact hKeep o _ metas signers ix hCpi sPost hB' (typedChainTrace_facts H tr' h0).1 hPol hSign hK1 hRun
/-- Collateral custody indexed by its token program, including frozen Token-2022 accounts. -/
abbrev TypedChainGlobalInvAtFor (tokenProg : Pubkey) := CustodyInv (·.isCollateralTokenFor tokenProg)
theorem typedChainGlobalInvAt_v1_iff (p v : Pubkey) (c : AccountDb) (d : Pubkey) :
    TypedChainGlobalInvAtFor splTokenProgId p v c d ↔ TypedChainGlobalInvAt p v c d := by
  simp only [TypedChainGlobalInvAtFor, TypedChainGlobalInvAt, CustodyInv, isCollateralTokenFor_v1_iff]
abbrev TypedToken2022GlobalInvAt := TypedChainGlobalInvAtFor splToken2022ProgId

end Percolator.Verify.TypedChainComposition
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedChainComposition."
