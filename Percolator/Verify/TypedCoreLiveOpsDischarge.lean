import Percolator.Verify.TypedCoreInsBufLink

/-!
Compiled Core insurance and buffer discharge for all 21 LiveOps.

The nine frame operations, four direct vault transfers, refresh, wind-down,
dead-leg clearing, resolution and resolved claims derive their financial laws from
serialized compiled execution. Liquidation includes both victim and takeover
settlement and the ADL status flip. Trade and matcher trade compose the compiled
settlement effects through matching and fees, including every matcher market.

The unified 21-operation theorem derives both market step laws and preserves
resolved zero fronting without assuming either Core financial record. For operations
other than insurance withdrawal it also supplies combined insurance and buffer steps
under the account typing, execution and unsigned pool-authority conditions, with
exact endpoint buffer cash. This completes the compiled discharge for issue 107.
-/
namespace Percolator.Verify.TypedCoreLiveOpsDischarge

open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator
open TypedChainComposition TypedInsuranceSpecs TypedInsCoreLiveOpsLaw TypedBufferNavAndBounty
open TypedModuleMathAndIns TypedBufferExitLiveness

/-- Resolved markets carry no outstanding insurance fronting. -/
def ResolvedFrontedZero (m : ChainAcct) : Prop :=
  acctMktStatus m = STATUS_RESOLVED → acctMktInsFronted m = 0

/-- The insurance law preserves the resolved-fronting invariant on live accounts. -/
theorem resolvedFrontedZero_of_ins_law {perc : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (law : MktInsStepLaw perc sg m1 m2)
    (live1 : isLiveMktAcct perc m1) (live2 : isLiveMktAcct perc m2)
    (zero : ResolvedFrontedZero m1) : ResolvedFrontedZero m2 := by
  intro resolved
  have before : acctMktStatus m1 ≠ STATUS_RESOLVED ∨ (acctMktInsFronted m1).toNat = 0 := by
    by_cases status : acctMktStatus m1 = STATUS_RESOLVED
    · exact Or.inr (congrArg UInt64.toNat (zero status))
    · exact Or.inl status
  have after := (law live1 live2).2.1 resolved before
  exact UInt64.toNat_inj.mp after

/-- Field preservation transports the resolved-fronting invariant without account typing. -/
theorem resolvedFrontedZero_of_fields {m1 m2 : ChainAcct}
    (status : acctMktStatus m2 = acctMktStatus m1)
    (front : acctMktInsFronted m2 = acctMktInsFronted m1)
    (zero : ResolvedFrontedZero m1) : ResolvedFrontedZero m2 := by
  intro resolved
  exact front.trans (zero (status.symm.trans resolved))

/-- Settlement cannot introduce fronting into a resolved market. -/
theorem resolvedFrontedZero_of_settleShape {m1 m2 : ChainAcct}
    (shape : InsSettleShape m1 m2) (zero : ResolvedFrontedZero m1) : ResolvedFrontedZero m2 := by
  obtain ⟨R, A, -, net, status, -, noFront, -⟩ := shape
  intro resolved
  have before : acctMktStatus m1 = STATUS_RESOLVED := by
    rcases status with same | ⟨-, winddown⟩
    · exact same.symm.trans resolved
    · exact absurd (winddown.symm.trans resolved) (by decide)
  have front := congrArg UInt64.toNat (zero before)
  change (acctMktInsFronted m1).toNat = 0 at front
  have amount := noFront before
  have after : (acctMktInsFronted m2).toNat = 0 := by omega
  exact UInt64.toNat_inj.mp after

/-- The five tracked fields needed by frame-operation discharge. -/
def InsBufFieldsEq (m1 m2 : ChainAcct) : Prop :=
  acctMktInsurance m2 = acctMktInsurance m1 ∧
  acctMktInsFronted m2 = acctMktInsFronted m1 ∧
  acctMktBuffer m2 = acctMktBuffer m1 ∧
  acctMktStatus m2 = acctMktStatus m1 ∧
  acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1

/-- Equal market reads preserve the five financial projections. -/
theorem insBufFieldsEq_of_market_eq {m1 m2 : ChainAcct}
    (same : Market.readBytes m2.data = Market.readBytes m1.data) : InsBufFieldsEq m1 m2 :=
  ⟨congrArg Market.insurance same, congrArg Market.insFronted same,
    congrArg Market.buffer same, congrArg Market.status same, congrArg Market.maxFrontBps same⟩

/-- A financial frame supplies the two laws and preserves resolved fronting. -/
theorem ins_buf_laws_of_fields_eq {perc : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (fields : InsBufFieldsEq m1 m2) (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw perc sg m1 m2 ∧ MktBufStepLaw perc sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  obtain ⟨cash, front, buffer, status, -⟩ := fields
  exact ⟨mktInsStepLaw_of_keepRecord status (congrArg UInt64.toNat front)
      (Nat.le_of_eq (congrArg UInt64.toNat cash.symm)),
    mktBufStepLaw_of_keepRecord status (congrArg UInt64.toNat buffer) (congrArg UInt64.toNat front),
    resolvedFrontedZero_of_fields status front zero⟩

/-- Preserving market bytes preserves both financial step laws. -/
theorem ins_buf_laws_of_data_eq {perc : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (same : m2.data = m1.data) :
    MktInsStepLaw perc sg m1 m2 ∧ MktBufStepLaw perc sg m1 m2 :=
  ⟨mktInsStepLaw_of_keepRecord (congrArg (fun d => (Market.readBytes d).status) same)
      (congrArg (fun d => (Market.readBytes d).insFronted.toNat) same)
      (Nat.le_of_eq (congrArg (fun d => (Market.readBytes d).insurance.toNat) same.symm)),
    mktBufStepLaw_of_keepRecord (congrArg (fun d => (Market.readBytes d).status) same)
      (congrArg (fun d => (Market.readBytes d).buffer.toNat) same)
      (congrArg (fun d => (Market.readBytes d).insFronted.toNat) same)⟩

/-- The market projection tracked by the insurance and buffer laws. -/
private def MarketInsBufEq (M N : Market) : Prop :=
  N.insurance = M.insurance ∧ N.insFronted = M.insFronted ∧ N.buffer = M.buffer ∧
    N.status = M.status ∧ N.maxFrontBps = M.maxFrontBps

private theorem MarketInsBufEq.refl (M : Market) : MarketInsBufEq M M :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem MarketInsBufEq.trans {M N P : Market}
    (h1 : MarketInsBufEq M N) (h2 : MarketInsBufEq N P) : MarketInsBufEq M P :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

private theorem insBufFieldsEq_of_lookup_data {o : Option ChainAcct} {m1 m2 a : ChainAcct}
    (new : o = some m2) (lookup : o = some a) (data : a.data = m1.data) : InsBufFieldsEq m1 m2 :=
  insBufFieldsEq_of_market_eq (congrArg Market.readBytes ((Option.some.inj (new.symm.trans lookup)) ▸ data))

private theorem vault_laws_of_records {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {pid key : Pubkey} {post : SvmState} {m1 m2 : ChainAcct} (op : LiveOp)
    (h1 : c.accts key = some m1) (h2 : (commitTx c metas sg post).accts key = some m2)
    (hIns : CoreLiveOpRecord op sg m1 m2) (hBuf : CoreBufLiveOpRecord op sg m1 m2)
    (hSt : acctMktStatus m2 = acctMktStatus m1) (hFr : acctMktInsFronted m2 = acctMktInsFronted m1) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord op sg m1 m2 ∧ CoreBufLiveOpRecord op sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) :=
  ⟨key, m1, m2, h1, h2, hIns, hBuf, mktInsStepLaw_of_any_core_liveOp op hIns,
    mktBufStepLaw_of_any_core_buf_liveOp op hBuf, resolvedFrontedZero_of_fields hSt hFr⟩

/-- Compiled insurance deposits derive both records without financial hypotheses. -/
theorem compiled_depositInsurance_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .depositInsurance sg m1 m2 ∧ CoreBufLiveOpRecord .depositInsurance sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨b, -, -, -, -, -, pre, result, noWrap⟩ :=
    TypedVaultSpecs.handleDepositInsurance_gen_noWrap bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  have cash : (acctMktInsurance (b.acct 1)).toNat ≤ (acctMktInsurance m2).toNat := by
    have eqCash : (acctMktInsurance m2).toNat =
        (acctMktInsurance (b.acct 1)).toNat + (byteArrayReadU64 ix 1).toNat :=
      (congrArg (UInt64.toNat ∘ Market.insurance) read).trans (u64_add_toNat_noWrap noWrap)
    exact eqCash ▸ Nat.le_add_right _ _
  exact vault_laws_of_records .depositInsurance pre.stPresent hm2
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insFronted) read, cash⟩
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.buffer) read,
      congrArg (UInt64.toNat ∘ Market.insFronted) read, congrArg Market.maxFrontBps read⟩
    (congrArg Market.status read) (congrArg Market.insFronted read)

/-- The compiled signer check supplies insurance-authority membership. -/
theorem compiled_withdrawInsurance_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleWithdrawInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      acctMktInsuranceAuth m1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth m1 ∈ sg ∧
      (acctMktInsurance m2).toNat < (acctMktInsurance m1).toNat ∧
      acctMktInsFronted m2 = acctMktInsFronted m1 ∧ acctMktStatus m2 = acctMktStatus m1 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨key, m1, m2, old, new, nonzero, signer, cash, front, status, ins, buf⟩ :=
    TypedCoreInsBufLink.compiled_withdrawInsurance_ins_buf_laws bounds policy hNe22 run
  exact ⟨key, m1, m2, old, new, nonzero, signer, cash, front, status, ins, buf,
    resolvedFrontedZero_of_fields status front⟩

/-- Compiled buffer withdrawals derive both records, including signer membership. -/
theorem compiled_withdrawBuffer_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleWithdrawBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .withdrawBuffer sg m1 m2 ∧ CoreBufLiveOpRecord .withdrawBuffer sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨b, auth, -, nonzero, authority, positive, funded, -, -, pre, result⟩ :=
    TypedVaultSpecs.handleWithdrawBuffer_gen bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  have preRead : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := pre.stRead
  rw [← preRead] at nonzero authority funded
  have net : (acctMktBuffer m2).toNat + (byteArrayReadU64 ix 1).toNat = (acctMktBuffer (b.acct 1)).toNat := by
    have eqBuf := congrArg UInt64.toNat (congrArg Market.buffer read)
    rw [UInt64.toNat_sub_of_le _ _ funded] at eqBuf
    have leBuf := UInt64.le_iff_toNat_le.mp funded
    dsimp only at eqBuf leBuf
    change (Market.readBytes m2.data).buffer.toNat + (byteArrayReadU64 ix 1).toNat =
      (Market.readBytes (b.acct 1).data).buffer.toNat
    omega
  exact vault_laws_of_records .withdrawBuffer pre.stPresent hm2
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insFronted) read,
      Nat.le_of_eq (congrArg (UInt64.toNat ∘ Market.insurance) read).symm, congrArg Market.maxFrontBps read⟩
    ⟨nonzero, (show acctMktBufferAuth (b.acct 1) = b.key 2 from authority) ▸ auth.signer,
      congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insurance) read,
      congrArg (UInt64.toNat ∘ Market.insFronted) read, (byteArrayReadU64 ix 1).toNat,
      UInt64.lt_iff_toNat_lt.mp positive, net⟩
    (congrArg Market.status read) (congrArg Market.insFronted read)

/-- Compiled reward claims preserve every insurance and buffer field. -/
theorem compiled_claimReward_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleClaimReward ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .claimReward sg m1 m2 ∧ CoreBufLiveOpRecord .claimReward sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨b, -, -, -, -, -, -, -, -, pre, result, -⟩ :=
    TypedVaultSpecs.handleClaimReward_complete bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  exact vault_laws_of_records .claimReward pre.stPresent hm2
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insFronted) read,
      Nat.le_of_eq (congrArg (UInt64.toNat ∘ Market.insurance) read).symm, congrArg Market.maxFrontBps read⟩
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.buffer) read,
      congrArg (UInt64.toNat ∘ Market.insFronted) read, congrArg Market.maxFrontBps read⟩
    (congrArg Market.status read) (congrArg Market.insFronted read)

/-- Permissionless wind-down changes only status and derives the zero-charge shape. -/
theorem compiled_startWindDown_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleStartWindDown ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .startWindDown sg m1 m2 ∧ CoreBufLiveOpRecord .startWindDown sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .startWindDown) (by simp) run
  obtain ⟨b, active, -, ⟨m2, hm2, -, -, read⟩, -⟩ :=
    TypedSimpleSpecs.handleStartWindDown_spec bounds defaultRun
  rw [committed] at hm2
  have status : acctMktStatus m2 = STATUS_WINDDOWN := congrArg Market.status read
  have insRecord : InsSettleShape b.mktAcct m2 := insSettleShape_flip active status
    (congrArg (UInt64.toNat ∘ Market.insurance) read) (congrArg (UInt64.toNat ∘ Market.insFronted) read)
    (congrArg Market.maxFrontBps read)
  have bufRecord : CoreBufLiveOpRecord .startWindDown sg b.mktAcct m2 :=
    ⟨insRecord, 0, (Nat.add_zero _).trans (congrArg (UInt64.toNat ∘ Market.buffer) read),
      Or.inr ⟨active, status⟩, congrArg Market.maxFrontBps read⟩
  exact ⟨b.mktKey, b.mktAcct, m2, b.mkt_some, hm2, insRecord, bufRecord,
    mktInsStepLaw_of_any_core_liveOp .startWindDown insRecord,
    mktBufStepLaw_of_any_core_buf_liveOp .startWindDown bufRecord, fun _ resolved =>
      absurd (status.symm.trans resolved) (by decide)⟩

private theorem insBufFieldsEq_of_untouched_size {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {pid key otherKey : Pubkey} {m1 m2 other : ChainAcct}
    {post t : SvmState} {sz : Nat}
    (committed : commitTx c metas sg t = commitTx c metas sg post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) (lookup : c.accts otherKey = some other)
    (size : other.data.size = sz) (neq : MktOff.size.toNat ≠ sz)
    (untouched : ∀ k, k ≠ otherKey → (c.accts k = none → metaIsWritable metas k = false) →
      (commitTx c metas sg t).accts k = c.accts k) :
    InsBufFieldsEq m1 m2 := by
  have different : key ≠ otherKey := fun same =>
    neq (live.2.1.symm.trans ((Option.some.inj ((same ▸ old).symm.trans lookup)) ▸ size))
  have same := untouched key different (by simp [old])
  rw [committed, new] at same
  exact insBufFieldsEq_of_market_eq (congrArg (fun a : ChainAcct => Market.readBytes a.data)
    (Option.some.inj (same.trans old)))

/-- Portfolio initialization cannot modify a present live market. -/
theorem compiled_initPortfolio_ins_buf_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleInitPortfolio ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .initPortfolio) (by simp) run
  have effect := TypedSimpleSpecs.initPortfolio_effect bounds defaultRun
  obtain ⟨b, -, -, untouched⟩ := effect.1
  obtain ⟨a, lookup, size, -, -⟩ := effect.2 b
  exact insBufFieldsEq_of_untouched_size committed old new live lookup size (by decide) untouched

/-- Matcher selection changes portfolio bytes and preserves a tracked live market. -/
theorem compiled_setPortfolioMatcher_ins_buf_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .setPortfolioMatcher) (by simp) run
  have effect := TypedSimpleSpecs.setPortfolioMatcher_effect bounds defaultRun
  obtain ⟨b, -, -, -, -, -, -, -, -, -, -, untouched⟩ := effect.1
  obtain ⟨a', lookup', -, size, -, -⟩ := effect.2 b
  exact insBufFieldsEq_of_untouched_size committed old new live lookup' size (by decide) untouched

open LeanSVM.Verify.SvmPeel LeanSVM.Verify.PeelFrameAuto
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open TypedSimpleSpecs
open Percolator.TypedAccounts TypedVaultSpecs

/-- Recover the checked buffer-add bound from the public transfer result. -/
theorem depositBuffer_checked
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas sg ix pid 7,
      (acctMktBuffer (b.acct 1)).toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
  obtain ⟨b, -, -, -, -, -, -, -, bound⟩ := handleDepositBuffer_gen_noWrap bounds policy hNe22 run
  exact ⟨b, bound⟩

/-- Buffer deposits derive both financial records from the compiled checked addition. -/
theorem compiled_depositBuffer_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .depositBuffer sg m1 m2 ∧ CoreBufLiveOpRecord .depositBuffer sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨b, -, -, -, -, -, pre, result, noWrap⟩ :=
    handleDepositBuffer_gen_noWrap bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  exact vault_laws_of_records .depositBuffer pre.stPresent hm2
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insFronted) read,
      Nat.le_of_eq (congrArg (UInt64.toNat ∘ Market.insurance) read).symm, congrArg Market.maxFrontBps read⟩
    ⟨⟨(byteArrayReadU64 ix 1).toNat,
        (congrArg (UInt64.toNat ∘ Market.buffer) read).trans (u64_add_toNat_noWrap noWrap)⟩,
      congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insurance) read,
      congrArg (UInt64.toNat ∘ Market.insFronted) read⟩
    (congrArg Market.status read) (congrArg Market.insFronted read)

private theorem key_ne_of_size
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {n : Nat} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} {m : ChainAcct} {sz : Nat}
    (old : c.accts key = some m) (size : (b.acct i).data.size = sz)
    (live : isLiveMktAcct pid m) (different : MktOff.size.toNat ≠ sz) : key ≠ b.key i := by
  intro same
  have account : b.acct i = m := by
    change c.acctOrEmpty (b.key i) = m
    rw [← same]
    exact LeanSVM.Verify.AgaveAuto.acctOrEmpty_eq_of_lookup old
  exact different (live.2.1.symm.trans (account ▸ size))

/-- Token transfers preserve a live market outside their checked DEX and state slots. -/
theorem vault_transfer_other_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas sg ix pid 7}
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    {hCpi : VerifyCpiHandler} {post : SvmState} {m1 m2 : ChainAcct}
    (result : PostGen codec b src dst mint amount du au hCpi post)
    (hNe22 : pid ≠ splToken2022ProgId)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) (dex : key ≠ b.key 0) (state : key ≠ b.key 1) :
    InsBufFieldsEq m1 m2 := by
  have kept : ∃ a, (commitTx c metas sg post).accts key = some a ∧
      a.owner = m1.owner ∧ a.data = m1.data := by
    rcases result.tokProg with token | token
    · have spl := result.spl token
      exact result.others key m1 dex state
        (key_ne_of_size b old spl.srcSize live (by decide))
        (key_ne_of_size b old spl.dstSize live (by decide)) old
    · have keep (i : Fin 7) (hi : i = src ∨ i = dst) (eqKey : key = b.key i) :=
        (result.tok22Keep token i hi (by
          have account : b.acct i = m1 := acctOrEmpty_eq_of_lookup (eqKey ▸ old)
          rw [account, live.1]
          exact hNe22)).1 m1 (eqKey ▸ old)
      by_cases source : key = b.key src
      · exact source ▸ keep src (Or.inl rfl) source
      by_cases dest : key = b.key dst
      · exact dest ▸ keep dst (Or.inr rfl) dest
      exact result.others key m1 dex state source dest old
  obtain ⟨a, lookup, -, data⟩ := kept
  exact insBufFieldsEq_of_lookup_data new lookup data

/-- A collateral transfer rewrites only DEX, portfolio and SPL token accounts. -/
private theorem collateral_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {b : TxSlotBundle c metas sg ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {pu : PortfolioHeader → PortfolioHeader} {hCpi : VerifyCpiHandler}
    {post : SvmState} {m1 m2 : ChainAcct}
    (pre : PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO)
    (result : PostGen (svm_codec PortfolioHeader) b src dst mint amount du pu hCpi post)
    (hNe22 : pid ≠ splToken2022ProgId)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  have d := key_ne_of_size b old pre.dexSize live (by decide)
  have p := key_ne_of_size b old pre.stSize live (by decide)
  exact vault_transfer_other_fields result hNe22 old new live d p

/-- Compiled collateral deposits leave every tracked live-market financial field unchanged. -/
theorem compiled_depositCollateral_ins_buf_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨b, -, -, -, -, pre, result, -⟩ :=
    handleDepositCollateral_complete bounds policy hNe22 run
  exact collateral_fields pre result.1 hNe22 old new live

/-- Compiled collateral withdrawals leave every tracked live-market financial field unchanged. -/
theorem compiled_withdrawCollateral_ins_buf_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨b, -, -, -, -, -, pre, result, -⟩ :=
    handleWithdrawCollateral_complete bounds policy hNe22 run
  exact collateral_fields pre result.1 hNe22 old new live

/-- Creating a fresh market leaves every already-live market's financial fields unchanged. -/
theorem compiled_createMarket_ins_buf_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleCreateMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .createMarket) (by simp) run
  obtain ⟨b, d, m, hd, hm, dex, size, magic, -, -, frame, -⟩ :=
    TypedSimpleSpecs.createMarket_effect bounds defaultRun
  have dSize : (b.tx.acct 0).data.size = Dex.size.toNat := by
    have eq : b.tx.acct 0 = d := acctOrEmpty_eq_of_lookup hd
    exact eq ▸ dex.2.1
  have dNe := key_ne_of_size b.tx old dSize live (by decide)
  have mNe : key ≠ b.mktKey := fun same =>
    (by decide : MAGIC_MARKET ≠ 0) (live.2.2.symm.trans (Option.some.inj ((same ▸ old).symm.trans hm) ▸ magic))
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtySlots [0, 1]) := by
    apply frame.weaken
    intro x hx
    apply b.tx.inDirtyDataSlots_sub_inDirtySlots
    rcases hx with hx | hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) hd dex.2.1 hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 1) (by simp) hm size hx
  have same := b.tx.commitTx_untouched_of_memStackOr rfl dirty (key := key) (fun i _ hit member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with eq | eq
    · exact dNe (hit.symm.trans (congrArg b.tx.key (Fin.ext eq : i = 0)))
    · exact mNe (hit.symm.trans (congrArg b.tx.key (Fin.ext eq : i = 1)))) (by simp [old])
  rw [committed, new] at same
  exact insBufFieldsEq_of_market_eq (congrArg (fun a : ChainAcct => Market.readBytes a.data)
    (Option.some.inj (same.trans old)))

/-- Oracle updates frame insurance, fronting, buffer, status and the fronting cap. -/
theorem compiled_updateOracle_ins_buf_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleUpdateOracle ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2) :
    InsBufFieldsEq m1 m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .updateOracle) (by simp) run
  have effect := TypedSimpleSpecs.oracle_effect bounds defaultRun
  obtain ⟨b, a, lookup, -⟩ := effect.1
  obtain ⟨-, size, -, writable, valid, writes⟩ := effect.2 b a lookup
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0]) :=
    writes.weaken fun _ hx => TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) lookup size hx
  by_cases tracked : key = b.mktKey
  · obtain ⟨a2, lookup2, -, -, -, read⟩ := Market.readBytes_commitTx b.tx rfl dirty
      (b.allNonDup 0) lookup (size ▸ Nat.le_refl _) writable
    have equal1 : a = m1 := Option.some.inj (lookup.symm.trans (tracked ▸ old))
    have equal2 : a2 = m2 := by
      rw [committed] at lookup2
      change (commitTx c metas sg post).accts b.mktKey = some a2 at lookup2
      exact Option.some.inj (lookup2.symm.trans (tracked ▸ new))
    have account : b.tx.acct 0 = a := acctOrEmpty_eq_of_lookup lookup
    have readPre : Market.readBytes a.data = Market.read b.tx.sPre b.mktData := by
      rw [← account]
      exact Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) (account ▸ size ▸ Nat.le_refl _)
    have fields := (TypedSimpleWire.oracleRules b valid defaultRun).2.2.2.2.2.2.2.2.2.2
    change Market.readBytes a2.data = Market.read t b.mktData at read
    have hI := congrArg Market.insurance fields
    have hF := congrArg Market.insFronted fields
    have hB := congrArg Market.buffer fields
    have hS := congrArg Market.status fields
    have hC := congrArg Market.maxFrontBps fields
    dsimp only at hI hF hB hS hC
    rw [← read, ← readPre, equal1, equal2] at hI hF hB hS hC
    exact ⟨hI, hF, hB, hS, hC⟩
  · have same := b.tx.commitTx_untouched_of_memStackOr rfl
      (dirty.weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots) (key := key) (fun i _ hit member =>
        tracked (hit.symm.trans (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp member))))) (by simp [old])
    rw [committed, new] at same
    exact insBufFieldsEq_of_market_eq (congrArg (fun a : ChainAcct => Market.readBytes a.data)
      (Option.some.inj (same.trans old)))

/-- DEX initialization writes fresh DEX/vault bytes and preserves every present live market. -/
theorem compiled_initDex_ins_buf_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (run : Core.SimpleOps.handleInitDex ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨b, -, -, -, d, s4, hd, size, -, -, -, vaultSize, -, writes, -, tail⟩ :=
    TypedSimpleSpecs.initDex_effect bounds policy (Or.inr ⟨hNe22, h22⟩)
      TypedSimpleWire.initDex_unpack_default run
  have nd := b.allNonDup
  have dNe := key_ne_of_size b.tx old (acctOrEmpty_eq_of_lookup hd ▸ size) live (by decide)
  have vNe := key_ne_of_size b.tx old vaultSize live (by decide)
  let dirty : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have avoidD : SlotsAvoid c metas sg dirty (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0])
      (fun i hi => Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))).mono
      fun _ hx => TypedSimpleWire.in_slot_dirty (nd 0) (by simp) hd size hx
  have avoidV : SlotsAvoid c metas sg dirty (b.tx.inDirtySlots [3]) :=
    SlotsAvoid.of_dirtySlots (b := b.tx)
      fun i hi => Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have inside : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have initialWrites : MemStackOr b.tx.sPre s4 (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ b.tx.inDirtySlots [3] x) :=
    writes.weaken fun _ => Or.imp_right fun hit =>
      ⟨3, by decide, nd 3, TypedSimpleWire.slot_contains_span inside hit⟩
  have avoid := ((TypedSimpleWire.lamports_avoid b.tx (nd 1)).union avoidV).union avoidD
  obtain ⟨a, lookup, -, data, -⟩ := (accountFrame_of_avoid bounds rfl (initialWrites.trans_union tail) avoid).present
    key m1 (fun h => h.elim dNe vNe) old
  exact insBufFieldsEq_of_lookup_data new lookup data

/-- Closing an account preserves the financial fields of markets that remain live. -/
theorem compiled_closeAccount_ins_buf_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m2) : InsBufFieldsEq m1 m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .closeAccount) (by simp) run
  obtain ⟨b, -, ne, -, hWrt, wj, hOwnPre, closeSize, size, hSzVal, -, hRun⟩ :=
    TypedSimpleSpecs.closeAccount_effect bounds defaultRun
  have fit4 : 4 ≤ closeSize.toNat := size.elim (· ▸ by decide) (· ▸ by decide)
  have ni := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  have hs : (b.tx.acct 0).data.size = closeSize.toNat := by
    have info := readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := []) (MemStackOr.refl _ _) ni
    change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
    exact info.symm.trans (congrArg UInt64.toNat hSzVal)
  have hold : c.accts b.accKey = some (b.tx.acct 0) :=
    present_of_data_size_pos (show 0 < (b.tx.acct 0).data.size by omega)
  have distinct : (0 : Fin 3) ≠ b.destCanon := fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)
  obtain ⟨_, mid, hFr0, hLam, magic⟩ := closeTail b.tx ni nj distinct hWrt wj hSzVal
    (Nat.le_of_eq hs.symm) fit4 b.dest_canon_key hRun
  have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ fit4
  have slot := b.tx.slot_info ni
  have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) : t.mem x = mid.mem x := by
    have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
    have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := TypedSimpleWire.lamports_avoid b.tx hj (D := fun _ => False)
      (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
    exact hLam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo), not_or.mpr ⟨sep nj, sep ni⟩⟩)
  have head := b.tx.hdr_unchanged_of_inDirtyDataSlots hFr0 ni
  have valid := slot_spanValid (slot_base_span (b := b.tx) (i := 0) (w := 88)
    (by simp [slotSize, ABI.maxPermittedDataIncrease])) ni
  have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
    (Nat.le_trans (Nat.add_le_add_left fit4 _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq ni hSzVal).2))
    (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left h4 _)⟩)))).trans magic
  obtain ⟨aPost, haPost, hPostOwn, hPostSz, -, -, -, hPostU32, -⟩ := b.tx.commitTx_dirty_readback _
    (i := 0) ni hold hWrt (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32)
      (by decide) x hx).symm)) fun x hx => (keep (.inr (.inl hx))).trans
        ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
  have hRet : IsRetiredAcct pid aPost := ⟨hPostOwn.trans hOwnPre, hPostSz ▸ h4, by
    rw [hPostU32 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    exact hm⟩
  have different : key ≠ b.accKey := fun same =>
    (by decide : MAGIC_MARKET ≠ MAGIC_CLOSED)
      (live.2.2.symm.trans (Option.some.inj ((committed ▸ haPost).symm.trans (same ▸ new)) ▸ hRet.2.2))
  have avoid := (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun _ h =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).union
    ((TypedSimpleWire.lamports_avoid b.tx nj).union (TypedSimpleWire.lamports_avoid b.tx ni))
  obtain ⟨a, lookup, -, data, -⟩ := (accountFrame_of_avoid bounds rfl (hFr0.trans_union hLam) avoid).present
    key m1 different old
  exact insBufFieldsEq_of_lookup_data new (committed ▸ lookup) data

/-- Reward claims change only reward fields of their market and frame other live markets. -/
theorem compiled_claimReward_ins_buf_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleClaimReward ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨b, -, -, -, -, -, -, -, -, pre, result, -⟩ :=
    handleClaimReward_complete bounds policy hNe22 run
  by_cases tracked : key = b.key 1
  · obtain ⟨a, lookup, -, -, read⟩ := result.stateCommit
    have equal1 : b.acct 1 = m1 := acctOrEmpty_eq_of_lookup (tracked ▸ old)
    have equal2 : a = m2 := Option.some.inj (lookup.symm.trans (tracked ▸ new))
    rw [equal1, equal2] at read
    exact ⟨congrArg Market.insurance read, congrArg Market.insFronted read,
      congrArg Market.buffer read, congrArg Market.status read, congrArg Market.maxFrontBps read⟩
  · exact vault_transfer_other_fields result hNe22 old new live
      (key_ne_of_size b old pre.dexSize live (by decide)) tracked

/-- All nine compiled financial frame operations preserve the five tracked fields. -/
theorem compiled_frame_liveOps_ins_buf_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (op : LiveOp)
    (scope : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
      .depositCollateral, .withdrawCollateral, .claimReward, .closeAccount, .setPortfolioMatcher])
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2) : InsBufFieldsEq m1 m2 := by
  cases op
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at scope
  all_goals first
    | contradiction
    | exact compiled_initDex_ins_buf_fields bounds policy hNe22 h22 run old new live1
    | exact compiled_createMarket_ins_buf_fields bounds run old new live1
    | exact compiled_updateOracle_ins_buf_fields bounds run old new
    | exact compiled_initPortfolio_ins_buf_fields bounds run old new live1
    | exact compiled_depositCollateral_ins_buf_fields bounds policy hNe22 run old new live1
    | exact compiled_withdrawCollateral_ins_buf_fields bounds policy hNe22 run old new live1
    | exact compiled_claimReward_ins_buf_fields bounds policy hNe22 run old new live1
    | exact compiled_closeAccount_ins_buf_fields bounds run old new live2
    | exact compiled_setPortfolioMatcher_ins_buf_fields bounds run old new live1

open TypedCoreInsBufLink TypedTradeWire1 Percolator.Core.Kernels.Specs

private theorem refresh_require_market (base other err : Ptr) : PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

attribute [local instance] refresh_require_market

private theorem settle_shapes_of_market_eq {m1 m2 : ChainAcct}
    (same : mktOf m2 = mktOf m1) : InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 := by
  obtain ⟨cash, front, buffer, status, bps⟩ := insBufFieldsEq_of_market_eq same
  exact ⟨insSettleShape_keep status (congrArg UInt64.toNat cash) (congrArg UInt64.toNat front) bps,
    bufChargeShape_of_eq (congrArg UInt64.toNat buffer) status bps⟩

private theorem refreshLeg_both
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () sPost) :
    ∃ u : DMPCtx c metas signers ix pid,
      c.accts (u.b.key 1) = some u.oM ∧
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) ∧
      ∀ {m1 m2 : ChainAcct},
        mktOf m1 = Market.read u.b.sPre (u.b.dataPtr 1) →
        mktOf m2 = Market.read sPost (u.b.dataPtr 1) →
        InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 := by
  unfold Core.TradeAndLiqOps.handleRefreshLeg at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
  have pf := u.pf
  svm_peel_step h
  obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi
    (k := 96) (by omega)
  have clock := o13_clock (room.mono (by omega)) hClk
  have hSp : StackRoom sC 56 := StackStep.room_after (need := 56) (k := 40) room clock.2
  have clockM : Market.read sC (u.b.dataPtr 1) = Market.read u.b.sPre (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm clock.1 (fun _ _ h => h.elim)
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs, hFR⟩ := findLegLoop_spec (h := hFind)
  subst sF
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_step h
  refine ⟨u, u.hM, ?_⟩
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hk
        svm_peel_all h
        refine ⟨txcert_stack pf clock.1 (o10_probe_cert pf hi _ hstep.2.1
          ((storeU8_ok_iff _ _ _ _ _ _).mpr rfl) h), fun {m1 m2} hm1 hm2 => ?_⟩
        have f := pf.leg hi
        have c1 := (Ctx.init : Ctx sC sC _ _ _ _ _ _ _ _).stackOnly f hstep.2.1
        obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl
          ((storeU8_ok_iff _ _ _ _ _ _).mpr rfl)
        have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r1) w1
        obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h
        have c3 := c2.wL f (by decide) (by decide) (c2.rl ▸ r2) w2
        exact settle_shapes_of_market_eq (hm2.trans (c3.rm.trans (hm1.trans clockM.symm).symm))
    · svm_peel_step h
      obtain ⟨rr, settled, settle, free⟩ := (bind_ok_iff ..).mp h
      refine ⟨txcert_stack pf clock.1 ((o13_settle_cert pf hi hSp (o10_first hFR hi) settle).1.trans
        (o13_free_cert pf hi free)), fun {m1 m2} hm1 hm2 => ?_⟩
      have after := (TypedTradeWire3.freeLegIfEmpty_pres pf hi free).2.1
      have shape := compiled_settleAndRefreshLeg_insBufShape (pid := pid) (sg := signers)
        pf hi slot false rfl rfl rfl rfl hSp settle (hm1.trans clockM.symm) (hm2.trans after)
      exact ⟨shape.1, shape.2.1⟩

/-- Both compiled refresh branches: the probe frames market bytes and settlement supplies the shapes. -/
theorem refreshLeg_shapes
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () sPost) :
    ∃ u : DMPCtx c metas signers ix pid,
      c.accts (u.b.key 1) = some u.oM ∧ ∀ {m1 m2 : ChainAcct},
      mktOf m1 = Market.read u.b.sPre (u.b.dataPtr 1) →
      mktOf m2 = Market.read sPost (u.b.dataPtr 1) →
      InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 :=
  let ⟨u, hM, _, hSh⟩ := refreshLeg_both hB hRun
  ⟨u, hM, hSh⟩

theorem refreshLeg_cert
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () sPost) :
    ∃ u : DMPCtx c metas signers ix pid,
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
  let ⟨u, _, hCert, _⟩ := refreshLeg_both hB hRun
  ⟨u, hCert⟩

private theorem dmp_commit_read {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (u : DMPCtx c metas sg ix pid)
    (cert : TxCert (u.b.sPreCpi hCpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) :
    ∃ m2, (commitTx c metas sg post).accts (u.b.key 1) = some m2 ∧
      mktOf m2 = Market.read post (u.b.dataPtr 1) := by
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ hx => dmp_foot_dirty u hx
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  exact ⟨m2, hm2, read⟩

private theorem settle_laws_of_shapes {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (ins : InsSettleShape m1 m2) (buf : BufChargeShape m1 m2) :
    InsSettleShape m1 m2 ∧ (InsSettleShape m1 m2 ∧ BufChargeShape m1 m2) ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) :=
  ⟨ins, ⟨ins, buf⟩, mktInsStepLaw_of_insSettleShape ins,
    mktBufStepLaw_of_settleChargeRecord ins buf, resolvedFrontedZero_of_settleShape ins⟩

/-- Compiled refresh derives both financial records and the resolved-fronting preservation law. -/
theorem compiled_refreshLeg_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .refreshLeg sg m1 m2 ∧ CoreBufLiveOpRecord .refreshLeg sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨u, _, cert, shapes⟩ := refreshLeg_both bounds run
  obtain ⟨m2, hm2, read⟩ := dmp_commit_read u cert
  obtain ⟨ins, buf⟩ := shapes u.rdM read
  exact ⟨u.b.key 1, u.oM, m2, u.hM, hm2, settle_laws_of_shapes ins buf⟩

/-- The two frame records are consequences of equality of the five financial fields. -/
private theorem frame_records {sg : List Pubkey} {m1 m2 : ChainAcct} (op : LiveOp)
    (scope : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
      .depositCollateral, .withdrawCollateral, .claimReward, .closeAccount, .setPortfolioMatcher])
    (fields : InsBufFieldsEq m1 m2) :
    CoreLiveOpRecord op sg m1 m2 ∧ CoreBufLiveOpRecord op sg m1 m2 := by
  obtain ⟨cash, front, buffer, status, bps⟩ := fields
  have cashN := Nat.le_of_eq (congrArg UInt64.toNat cash.symm)
  have frontN := congrArg UInt64.toNat front
  have bufferN := congrArg UInt64.toNat buffer
  cases op
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at scope
  all_goals first
    | contradiction
    | exact ⟨⟨status, frontN, cashN, bps⟩, ⟨status, bufferN, frontN, bps⟩⟩

/-- Compiled frame operations discharge both laws and preserve resolved fronting. -/
theorem compiled_frame_liveOps_discharge_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (op : LiveOp)
    (scope : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
      .depositCollateral, .withdrawCollateral, .claimReward, .closeAccount, .setPortfolioMatcher])
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 :=
  ins_buf_laws_of_fields_eq
    (compiled_frame_liveOps_ins_buf_fields op scope bounds policy h22 hNe22 run old new live1 live2) zero

/-- Compiled frame operations provide combined insurance and buffer steps with exact endpoint cash. -/
theorem compiled_frame_liveOps_combined_ins_buf_steps
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid poolKey : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}
    (op : LiveOp)
    (scope : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
      .depositCollateral, .withdrawCollateral, .claimReward, .closeAccount, .setPortfolioMatcher])
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) (exec : CoreBufExecution op m1 m2)
    (authority : acctMktInsuranceAuth m1 = poolKey) (nonzero : poolKey ≠ Pubkey.zero)
    (unsigned : poolKey ∉ sg) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 ∧
      CombinedInsStep pid poolKey (acctMktMaxFrontBps m1).toNat
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, 0,
          decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, 0,
          decide (acctMktStatus m2 = STATUS_RESOLVED)) ∧
      ∃ a b, CombinedBufStep pid poolKey a b ∧ BufferTrace a b ∧
        a.cash = (acctMktBuffer m1).toNat ∧ b.cash = (acctMktBuffer m2).toNat := by
  have fields := compiled_frame_liveOps_ins_buf_fields op scope bounds policy h22 hNe22 run old new live1 live2
  obtain ⟨insRecord, bufRecord⟩ := frame_records (sg := sg) op scope fields
  obtain ⟨ins, buf, combined, trace⟩ := compiled_core_dispatch_ins_buf_laws op exec
    insRecord bufRecord live1 live2 authority nonzero unsigned
  exact ⟨ins, buf, (ins_buf_laws_of_fields_eq (perc := pid) (sg := sg) fields zero).2.2, combined, trace⟩

/-- Exact market routing, including the branch with outstanding resolved claims. -/
private theorem sweepResolvedDust_market_eq {d m p : Ptr} (pf : PFrame d m p)
    {s t : SvmState} (resolved : (Market.read s m).status = STATUS_RESOLVED)
    (run : Core.Kernels.sweepResolvedDust d m s = .ok () t) :
    Market.read t m = if (Market.read s m).totalPosPnl = 0 then
      (TypedDustRouting.dustSweepSpec
        (decide ((Market.read s m).insuranceAuth ≠ Pubkey.zero))
        (decide ((Market.read s m).bufferAuth ≠ Pubkey.zero))
        (decide ((Market.read s m).rewardRecipient ≠ Pubkey.zero))
        (Dex.readBytes ByteArray.empty) (Market.read s m)).2 else Market.read s m := by
  by_cases pos : (Market.read s m).totalPosPnl = 0
  · rw [ite_eq_left pos]
    have eqM := (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl pos resolved run).1.2
    exact eqM.trans ((TypedCoreInsBufLink.dustSweepSpec_snd_indep) _ _ _ _ _ _)
  · rw [ite_eq_right pos]
    have f := pf.leg (i := 0) (by decide)
    have c := (Ctx.init : Ctx s s d m p (Core.Kernels.legPtrAt p 0) _ _ _ _)
    unfold Core.Kernels.sweepResolvedDust at run
    ctx_peel run
    split at run
    · rename_i zero
      exact (pos (eq_of_beq zero)).elim
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      rfl

/-- The compiled dust sweep preserves zero fronting, including its no-op branch. -/
private theorem sweepResolvedDust_front_zero {d m p : Ptr} (pf : PFrame d m p)
    {s t : SvmState} (front : (Market.read s m).insFronted = 0)
    (resolved : (Market.read s m).status = STATUS_RESOLVED)
    (run : Core.Kernels.sweepResolvedDust d m s = .ok () t) : (Market.read t m).insFronted = 0 := by
  by_cases pos : (Market.read s m).totalPosPnl = 0
  · exact (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl pos resolved run).2.2.1.2.1
  · rw [sweepResolvedDust_market_eq pf resolved run, ite_eq_right pos]
    exact front

private theorem closeSide_insBufEq {d m p : Ptr} (pf : PFrame d m p)
    (long : Bool) (raw : UInt64) (wd : Bool) {s t : SvmState} (room : StackRoom s 16)
    (run : (if long then Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
      Market.adlLongOff raw wd else Core.Kernels.closeSingleLegSide m Market.oiShortOff
      Market.rawBasisShortOff Market.adlShortOff raw wd) s = .ok () t) :
    MarketInsBufEq (Market.read s m) (Market.read t m) := by
  have h : Core.Kernels.closeSingleLegSide m (InvMkt.sOi long) (InvMkt.sRaw long)
      (InvMkt.sAdl long) raw wd s = .ok () t := by
    cases long
    all_goals exact run
  obtain ⟨oi, adl, -, read, -, -⟩ := InvMkt.closeSide_effect long pf.vm room h
  rw [read]
  cases long
  all_goals exact MarketInsBufEq.refl _

private theorem clear_tail_insBufEq {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot : UInt64) (room : StackRoom s 40)
    (h : (do
      Leg.set_side (Core.Kernels.legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (Core.Kernels.legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      Core.Kernels.syncLegMargins m p i slot
      Core.Kernels.freeLegIfEmpty p i : SolanaM Unit) s = .ok () t) :
    MarketInsBufEq (Market.read s m) (Market.read t m) := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (Core.Kernels.legPtrAt p i) _ _ _ _)
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  obtain ⟨_, mid, sync, free⟩ := (bind_ok_iff ..).mp h
  have room3 : StackRoom s3 40 := by
    simpa only [LeanSVM.Verify.MathSpecs.StackRoom, sp3, sp2, sp1] using room
  have syncM := (TypedKernelInvPfl.syncLegMargins_preserves_lockedMm pf hi slot s3 mid room3 sync).2.2.1
  have freeM := (TypedTradeWire3.freeLegIfEmpty_pres pf hi free).2.1
  rw [freeM, syncM, c.rm]
  exact MarketInsBufEq.refl _

private theorem clear_rest_insBufEq {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot raw : UInt64) (side : UInt8) (wd : Bool) (room : StackRoom s 56)
    (h : o13Rest m p i slot raw side wd s = .ok () t) :
    MarketInsBufEq (Market.read s m) (Market.read t m) := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨long, h⟩ | ⟨long, h⟩
  all_goals
    obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
    have run : (if side == SIDE_LONG then Core.Kernels.closeSingleLegSide m Market.oiLongOff
        Market.rawBasisLongOff Market.adlLongOff raw wd else Core.Kernels.closeSingleLegSide m
        Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s = .ok () mid := by
      simpa only [long, Bool.false_eq_true, ↓reduceIte] using close
    exact (closeSide_insBufEq pf (side == SIDE_LONG) raw wd (room.mono (by decide)) run).trans
      (clear_tail_insBufEq pf hi slot
        (StackStep.room_after room (closeSingleLegSide_frame pf (side == SIDE_LONG) raw wd
          (room.mono (by decide)) run).2) tail)

private theorem settle_effect_transport {M N P : Market}
    (effect : SettleEffect M N) (fields : MarketInsBufEq N P) :
    SettleEffect M P := by
  obtain ⟨cash, front, buffer, status, bps⟩ := fields
  constructor
  · simpa only [cash, front, status, bps] using effect.1
  · simpa only [buffer] using effect.2

theorem clearDeadLeg_effect
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ u : DMPCtx c metas sg ix pid, c.accts (u.b.key 1) = some u.oM ∧
      SettleEffect (Market.read u.b.sPre (u.b.dataPtr 1))
        (Market.read post (u.b.dataPtr 1)) := by
  unfold Core.TradeAndLiqOps.handleClearDeadLeg at run
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds parse chk r1 r2
  have pf := u.pf
  refine ⟨u, u.hM, ?_⟩
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi
    (k := 2048) (by omega)
  svm_peel_step h
  obtain ⟨slot, sc, clock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨clockM, clockS⟩ := o13_clock (room.mono (by omega)) clock
  svm_peel_all h
  obtain ⟨idx, sf, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, first⟩ := findLegLoop_spec _ _ _ _ _ _ find
  subst sf
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  obtain ⟨rr, settled, settle, h⟩ := (bind_ok_iff ..).mp h
  have shape := settle_effect (s := sc) (t := settled) (ret := rr) pf hi slot true rfl rfl rfl rfl
    (o13_room room clockS (by omega)) settle
  have cert := o13_settle_cert pf hi (o13_room room clockS (by omega)) (o10_first first hi) settle
  obtain ⟨fresh, mem, stack, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO) (mkt := u.b.slotPtr 1)
    (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr) (curSlot := slot)
    (o13_room room (clockS.trans cert.2.1) (by omega)) h
  have fields := clear_rest_insBufEq pf hi slot _ _ _
    (o13_room room ((clockS.trans cert.2.1).trans stack) (by omega)) rest
  have freshM := Market.read_eq_of_memStackOr pf.vm mem (fun _ _ h => h)
  have preM : Market.read sc (u.b.dataPtr 1) = Market.read u.b.sPre (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm clockM (fun _ _ h => h)
  rw [freshM] at fields
  exact preM ▸ settle_effect_transport shape fields

/-- Dead-leg clearing derives its financial shapes from settlement and the compiled clearing tail. -/
theorem compiled_clearDeadLeg_ins_buf_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .clearDeadLeg sg m1 m2 ∧ CoreBufLiveOpRecord .clearDeadLeg sg m1 m2 ∧
      MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨u, -, effect⟩ := clearDeadLeg_effect bounds run
  obtain ⟨v, -, -, -, -, cert⟩ := handleClearDeadLeg_core_spec w bounds run
  obtain ⟨m2, hm2, read⟩ := dmp_commit_read u cert
  obtain ⟨ins, buf⟩ := effect_shapes effect u.rdM read
  exact ⟨u.b.key 1, u.oM, m2, u.hM, hm2, settle_laws_of_shapes ins buf⟩

/-- Successful checked insurance additions make authorized dust routing monotone. -/
private theorem sweepResolvedDust_insurance_mono {d m p : Ptr} (pf : PFrame d m p)
    {s t : SvmState} (auth : (Market.read s m).insuranceAuth ≠ Pubkey.zero)
    (h : Core.Kernels.sweepResolvedDust d m s = .ok () t) :
    (Market.read s m).insurance.toNat ≤ (Market.read t m).insurance.toNat := by
  have f := pf.leg (i := 0) (by decide)
  have c := (Ctx.init : Ctx s s d m p (Core.Kernels.legPtrAt p 0) _ _ _ _)
  have authRead : readPubkey s (Market.ptr_insuranceAuth m) ≠ Pubkey.zero := auth
  unfold Core.Kernels.sweepResolvedDust at h
  ctx_peel h
  split at h
  · ctx_peel h
    simp only [decide_eq_false authRead, Bool.not_false, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at h
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      rw [c.rm]
      try dsimp only at *
      u64_arith
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact Nat.le_refl _

private theorem resolved_sweep_common {d m p : Ptr} (pf : PFrame d m p)
    {s t : SvmState} {m1 m2 : ChainAcct}
    (res : (Market.read s m).status = STATUS_RESOLVED)
    (front0 : (Market.read s m).insFronted = 0)
    (hAuth : (Market.read s m).insuranceAuth = (mktOf m1).insuranceAuth)
    (hIns : (Market.read s m).insurance = (mktOf m1).insurance)
    (hBuf : (Market.read s m).buffer = (mktOf m1).buffer)
    (after : mktOf m2 = Market.read t m)
    (run : Core.Kernels.sweepResolvedDust d m s = .ok () t) :
    acctMktStatus m2 = STATUS_RESOLVED ∧
    (acctMktInsFronted m2).toNat = 0 ∧
    (acctMktInsuranceAuth m1 ≠ Pubkey.zero →
      (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat) ∧
    (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat ∧
    (mktOf m2).totalPosPnl = (Market.read s m).totalPosPnl := by
  have route := sweepResolvedDust_market_eq pf res run
  have front := sweepResolvedDust_front_zero pf front0 res run
  refine ⟨?_, congrArg UInt64.toNat ((congrArg Market.insFronted after).trans front), ?_, ?_, ?_⟩
  · change (mktOf m2).status = STATUS_RESOLVED
    rw [after, route]
    split
    · exact (TypedCoreInsBufLink.dustSweepSpec_status ..).trans res
    · exact res
  · intro auth
    have mono := sweepResolvedDust_insurance_mono pf (hAuth.symm ▸ auth) run
    change (mktOf m1).insurance.toNat ≤ (mktOf m2).insurance.toNat
    simpa only [hIns, ← after] using mono
  · change (mktOf m2).buffer.toNat ≤ (mktOf m1).buffer.toNat
    by_cases pos : (Market.read s m).totalPosPnl = 0
    · have fields := (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl pos res run).2.2.1
      rw [after, fields.2.2.2.2, hBuf]
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    · rw [after, route, ite_eq_right pos, hBuf]
      exact Nat.le_refl _
  · rw [after, route]
    split
    · rw [TypedCoreInsBufLink.dustSweepSpec_totalPosPnl]
    · rfl

theorem resolution_sweep_records {d m p : Ptr} (pf : PFrame d m p)
    {s t : SvmState} {m1 m2 : ChainAcct}
    (status : (mktOf m1).status = STATUS_WINDDOWN)
    (read : Market.read s m = {mktOf m1 with
      status := STATUS_RESOLVED, insFronted := 0
      resolvedNum := min (mktOf m1).realizedPool (mktOf m1).totalPosPnl,
      resolvedDen := (mktOf m1).totalPosPnl})
    (after : mktOf m2 = Market.read t m)
    (run : Core.Kernels.sweepResolvedDust d m s = .ok () t) :
    CoreLiveOpRecord .resolveMarket [] m1 m2 ∧ BufResolvedSweep m1 m2 := by
  have res : (Market.read s m).status = STATUS_RESOLVED := by rw [read]
  have route := sweepResolvedDust_market_eq pf res run
  obtain ⟨status2, zero, cash, buffer, tot⟩ := resolved_sweep_common pf res
    (by rw [read]) (by rw [read]) (by rw [read]) (by rw [read]) after run
  have pre : bufPreSweep m1 m2 = Market.read s m := by
    simp only [bufPreSweep, status, ↓reduceIte]
    exact read.symm
  have routing : BufResolvedRouting m1 m2 := by
    change (mktOf m2).totalPosPnl.toNat ≤ (mktOf m1).totalPosPnl.toNat ∧ _
    exact ⟨Nat.le_of_eq (congrArg UInt64.toNat (tot.trans (by rw [read]))), by rw [pre, after, route]⟩
  exact ⟨⟨status2, zero, cash⟩, ⟨Or.inl status, status2, zero, buffer, routing⟩⟩

/-- Resolution derives both financial laws and establishes zero fronting from compiled execution. -/
theorem compiled_resolveMarket_ins_buf_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .resolveMarket sg m1 m2 ∧ CoreBufLiveOpRecord .resolveMarket sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .resolveMarket) (by simp) run
  have effect := TypedSimpleSpecs.resolveMarket_effect bounds defaultRun
  obtain ⟨v, d0, m0, -, hm0, -, status, -⟩ := effect.1
  obtain ⟨b, d, m, mid, hd, hm, dex, market, -, pf, writes, -, read, sweep⟩ := effect.2
  have same : m0 = m := Option.some.inj (hm0.symm.trans hm)
  subst m0
  have tail := sweepResolvedDust_frame pf sweep
  have touched : MemStackOr b.tx.sPre t (fun x =>
      inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (writes.weaken fun _ => Or.inr).trans_same (tail.weaken fun _ h =>
      h.imp (inFieldSpans_inSpan pf.vd (by decide)) (inFieldSpans_inSpan pf.vm (by decide)))
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0, 1]) := by
    apply touched.weaken
    intro x hx
    rcases hx with hx | hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) hd dex.2.1 hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 1) (by simp) hm market.2.1 hx
  obtain ⟨m2, hm2, -, -, -, postRead⟩ := Market.readBytes_commitTx b.tx rfl dirty
    (b.allNonDup 1) hm (market.2.1 ▸ Nat.le_refl _) b.mkt_writable
  rw [committed] at hm2
  obtain ⟨ins, buf⟩ := resolution_sweep_records pf status read postRead sweep
  have zero : ResolvedFrontedZero m2 := fun _ => UInt64.toNat_inj.mp ins.2.1
  exact ⟨b.mktKey, m, m2, hm, hm2, ins, ⟨status, buf⟩,
    mktInsStepLaw_of_any_core_liveOp .resolveMarket ins,
    mktBufStepLaw_of_any_core_buf_liveOp .resolveMarket ⟨status, buf⟩, zero⟩

/-- Resolution's explicit zero-fronting write survives the compiled dust sweep. -/
theorem compiled_resolveMarket_resolvedFrontedZero
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      ResolvedFrontedZero m2 :=
  let ⟨key, m1, m2, h1, h2, _, _, _, _, zero⟩ := compiled_resolveMarket_ins_buf_laws bounds run
  ⟨key, m1, m2, h1, h2, zero⟩

open Percolator.Core.Kernels

private theorem claim_tail_market_inputs {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (pay pp : UInt64)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t) :
    ∃ mid, sweepResolvedDust d m mid = .ok () t ∧
      Market.read mid m = {Market.read s m with
        realizedPool := (Market.read s m).realizedPool - pay
        totalPosPnl := (Market.read s m).totalPosPnl - pp} ∧
      pp.toNat ≤ (Market.read s m).totalPosPnl.toNat := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    obtain ⟨_, mid, free, sweep⟩ := (bind_ok_iff ..).mp h
    have same := (TypedTradeWire3.freeLegIfEmpty_pres pf hi free).2.1
    refine ⟨mid, sweep, ?_, ?_⟩
    · rw [same, c.rm]
      all_goals
        try have zpay : pay = 0 := u64_eq_zero_of_not_pos (by assumption)
        try have zpp : pp = 0 := u64_eq_zero_of_not_pos (by assumption)
        simp_all only [UInt64.sub_zero]
    · try dsimp only at *
      try have zpp : pp = 0 := u64_eq_zero_of_not_pos (by assumption)
      u64_arith

private theorem claim_sweep_records {d m p : Ptr} (pf : PFrame d m p)
    {s t : SvmState} {m1 m2 : ChainAcct} (pay pp : UInt64)
    (status : (mktOf m1).status = STATUS_RESOLVED)
    (zero1 : ResolvedFrontedZero m1)
    (bound : pp.toNat ≤ (mktOf m1).totalPosPnl.toNat)
    (payout : pay = if (mktOf m1).resolvedDen = 0 then 0 else
      UInt64.ofNat (pp.toNat * (mktOf m1).resolvedNum.toNat / (mktOf m1).resolvedDen.toNat))
    (read : Market.read s m = {mktOf m1 with
      realizedPool := (mktOf m1).realizedPool - pay
      totalPosPnl := (mktOf m1).totalPosPnl - pp})
    (after : mktOf m2 = Market.read t m)
    (run : Core.Kernels.sweepResolvedDust d m s = .ok () t) :
    CoreLiveOpRecord .claimResolved [] m1 m2 ∧ BufResolvedSweep m1 m2 := by
  have res : (Market.read s m).status = STATUS_RESOLVED := by simpa only [read] using status
  have route := sweepResolvedDust_market_eq pf res run
  have front1 : (mktOf m1).insFronted = 0 := zero1 status
  obtain ⟨status2, zero, cash, buffer, tot0⟩ := resolved_sweep_common pf
    res (by simpa only [read] using front1) (by rw [read]) (by rw [read]) (by rw [read]) after run
  have tot : (mktOf m2).totalPosPnl = (mktOf m1).totalPosPnl - pp := tot0.trans (by rw [read])
  have totNat : (mktOf m2).totalPosPnl.toNat = (mktOf m1).totalPosPnl.toNat - pp.toNat := by
    rw [tot, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr bound)]
  have claimed : (mktOf m1).totalPosPnl.toNat - (mktOf m2).totalPosPnl.toNat = pp.toNat := by omega
  have notWinddown : (mktOf m1).status ≠ STATUS_WINDDOWN := by
    rw [status]
    decide
  have pre : bufPreSweep m1 m2 = Market.read s m := by
    rw [bufPreSweep, ite_eq_right notWinddown]
    dsimp only
    rw [claimed, ← payout, read]
    have eqTot : UInt64.ofNat ((mktOf m1).totalPosPnl.toNat - pp.toNat) =
        (mktOf m1).totalPosPnl - pp := by
      rw [← UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr bound), UInt64.ofNat_toNat]
    rw [eqTot]
  have routing : BufResolvedRouting m1 m2 := by
    change (mktOf m2).totalPosPnl.toNat ≤ (mktOf m1).totalPosPnl.toNat ∧ _
    exact ⟨by omega, by rw [pre, after, route]⟩
  exact ⟨⟨status, status2, zero, cash⟩, ⟨Or.inr status, status2, zero, buffer, routing⟩⟩

private def claimResolvedBody (d m p idx : Ptr) : SolanaM Unit := do
  let pp ← Leg.get_posPnl (legPtrAt p idx)
  let num ← Market.get_resolvedNum m
  let den ← Market.get_resolvedDen m
  let pay ← if den == 0 || pp == 0 then pure 0 else LeanSVM.Math.mulDiv64 pp num den
  if pay > 0 then
    let _ ← Market.sub_realizedPool m pay
    let _ ← Dex.sub_totalResidual d pay
    let _ ← PortfolioHeader.add_capital p pay
    let _ ← Dex.add_totalCapital d pay
  if pp > 0 then
    let _ ← Market.sub_totalPosPnl m pp
  Leg.set_posPnl (legPtrAt p idx) 0
  freeLegIfEmpty p idx
  sweepResolvedDust d m

theorem claimResolved_body_records {d m p idx : Ptr} (pf : PFrame d m p)
    (hi : idx.toNat < 8) {s post : SvmState} {m1 m2 : ChainAcct} (room : StackRoom s 8)
    (before : mktOf m1 = Market.read s m) (after : mktOf m2 = Market.read post m)
    (status : (mktOf m1).status = STATUS_RESOLVED) (zero : ResolvedFrontedZero m1)
    (h : claimResolvedBody d m p idx s = .ok () post) :
    CoreLiveOpRecord .claimResolved [] m1 m2 ∧ CoreBufLiveOpRecord .claimResolved [] m1 m2 := by
  unfold claimResolvedBody at h
  svm_peel_all h
  let pp := (Leg.read s (legPtrAt p idx)).posPnl
  suffices ∃ pay paid, Market.read paid m = Market.read s m ∧
      (pay = if (mktOf m1).resolvedDen = 0 then 0 else
        UInt64.ofNat (pp.toNat * (mktOf m1).resolvedNum.toNat / (mktOf m1).resolvedDen.toNat)) ∧
      (do
        if pay > 0 then
          let _ ← Market.sub_realizedPool m pay
          let _ ← Dex.sub_totalResidual d pay
          let _ ← PortfolioHeader.add_capital p pay
          let _ ← Dex.add_totalCapital d pay
        if pp > 0 then
          let _ ← Market.sub_totalPosPnl m pp
        Leg.set_posPnl (legPtrAt p idx) 0
        freeLegIfEmpty p idx
        sweepResolvedDust d m : SolanaM Unit) paid = .ok () post by
    obtain ⟨pay, paid, paidRead, payout, hTail⟩ := this
    obtain ⟨mid, sweep, read, bound⟩ := claim_tail_market_inputs pf hi pay pp hTail
    obtain ⟨ins, buf⟩ := claim_sweep_records (m1 := m1) (m2 := m2) (s := mid) (t := post) pf pay pp
      status zero (by simpa only [before, paidRead] using bound) payout
      (by simpa only [before, paidRead] using read) after sweep
    exact ⟨ins, status, buf⟩
  rcases dmp_ifRun h with ⟨cond, h⟩ | ⟨cond, h⟩
  · rw [pure_bind] at h
    refine ⟨0, s, rfl, ?_, h⟩
    change (_ == 0 || _ == 0) = true at cond
    rcases (Bool.or_eq_true ..).mp cond with den | hpp
    · rw [before, show (Market.read s m).resolvedDen = 0 from eq_of_beq den, ite_eq_left rfl]
    · have eqPp : pp = 0 := eq_of_beq hpp
      simp only [eqPp, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_div]
      split
      all_goals rfl
  · obtain ⟨pay, paid, divideRun, h⟩ := (bind_ok_iff ..).mp h
    have step := mulDiv64_step room divideRun
    have paidRead := Market.read_eq_of_memStackOr pf.vm step.2.2.2.1 (fun _ _ h => h)
    have exactPay : pay.toNat = pp.toNat * (Market.read s m).resolvedNum.toNat / (Market.read s m).resolvedDen.toNat :=
      (LeanSVM.Verify.MathAuto.mulDiv64_lift room.1 divideRun).2.1
    have nonzero : (Market.read s m).resolvedDen ≠ 0 := fun z =>
      cond (by simp only [show s.readU64 (m + Market.resolvedDenOff) = 0 from z, beq_self_eq_true, Bool.true_or])
    exact ⟨pay, paid, paidRead, by rw [before, ite_eq_right nonzero, ← exactPay, UInt64.ofNat_toNat], h⟩

theorem claimResolved_prefix
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ (u : DMPCtx c metas sg ix pid) (idx : UInt64),
      c.accts (u.b.key 1) = some u.oM ∧ idx.toNat < 8 ∧
      (Market.read u.b.sPre (u.b.dataPtr 1)).status = STATUS_RESOLVED ∧
      claimResolvedBody (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) idx
        (u.b.sPreCpi hCpi) = .ok () post := by
  unfold Core.TradeAndLiqOps.handleClaimResolved at run
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, parse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, chk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, r1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, r2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds parse chk r1 r2
  have pf := u.pf
  svm_peel_all h
  have res : (Market.read u.b.sPre (u.b.dataPtr 1)).status = STATUS_RESOLVED := by assumption
  obtain ⟨idx, sf, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, first⟩ := findLegLoop_spec _ _ _ _ _ _ find
  subst sf
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  change claimResolvedBody (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) idx
    (u.b.sPreCpi hCpi) = .ok () post at h
  exact ⟨u, idx, u.hM, hi, res, h⟩

/-- Resolved claims derive their records from the compiled payout and exact dust routing. -/
theorem compiled_claimResolved_ins_buf_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      (ResolvedFrontedZero m1 →
        CoreLiveOpRecord .claimResolved sg m1 m2 ∧ CoreBufLiveOpRecord .claimResolved sg m1 m2 ∧
        MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧ ResolvedFrontedZero m2) := by
  obtain ⟨u, idx, -, hi, res, bodyRun⟩ := claimResolved_prefix bounds run
  obtain ⟨v, cert⟩ := handleClaimResolved_cert w bounds run
  obtain ⟨m2, hm2, read⟩ := dmp_commit_read u cert
  refine ⟨u.b.key 1, u.oM, m2, u.hM, hm2, fun zero => ?_⟩
  have room : StackRoom (u.b.sPreCpi hCpi) 8 :=
    TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi (k := 8) (by omega)
  obtain ⟨ins, buf⟩ := claimResolved_body_records (m1 := u.oM) (m2 := m2) (s := u.b.sPreCpi hCpi) u.pf hi room
    (u.rdM.trans (dmp_mkt_mem (u.b.sPreCpi_mem hCpi) (u.b.dataPtr 1)).symm) read
    ((congrArg Market.status u.rdM).trans res) zero bodyRun
  exact ⟨ins, buf, mktInsStepLaw_of_any_core_liveOp .claimResolved ins,
    mktBufStepLaw_of_any_core_buf_liveOp .claimResolved buf, fun _ => UInt64.toNat_inj.mp ins.2.2.1⟩

namespace FinancialTrade

open TypedTradeWire3 Core.TradeAndLiqOps
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.MathSpecs
open TypedKernelInvPfl (closeCap_frame)

def FinancialEffect (s t : SvmState) (_d m : Ptr) : Prop :=
  SettleEffect (Market.read s m) (Market.read t m)

theorem FinancialEffect.of_fields {s t : SvmState} {d m : Ptr}
    (fields : MarketInsBufEq (Market.read s m) (Market.read t m)) : FinancialEffect s t d m := by
  obtain ⟨cash, front, buffer, status, bps⟩ := fields
  exact (TypedCoreInsBufLink.effect_keep) cash front status buffer bps

private theorem FinancialEffect.of_mkt_eq {s t : SvmState} {d m : Ptr}
    (market : Market.read t m = Market.read s m) : FinancialEffect s t d m := by
  apply FinancialEffect.of_fields
  rw [market]
  exact MarketInsBufEq.refl _

private theorem FinancialEffect.of_reads {s t : SvmState} {d m : Ptr}
    (_dex : Dex.read t d = Dex.read s d) (market : Market.read t m = Market.read s m) :
    FinancialEffect s t d m :=
  FinancialEffect.of_mkt_eq market

theorem FinancialEffect.trans {s t u : SvmState} {d m : Ptr}
    (a : FinancialEffect s t d m) (b : FinancialEffect t u d m) : FinancialEffect s u d m :=
  (TypedCoreInsBufLink.effect_trans) a b

theorem financial_stack {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (mem : MemStackOr s t (fun _ => False)) : FinancialEffect s t d m :=
  FinancialEffect.of_reads
    (Dex.read_eq_of_memStackOr pf.vd mem fun _ _ h => h.elim)
    (Market.read_eq_of_memStackOr pf.vm mem fun _ _ h => h.elim)

variable {d m p q : Ptr} {s s' t : SvmState}
private structure Quad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr
abbrev Quad.QF (Q : Quad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
private theorem _root_.Percolator.Verify.TypedTradeWire3.QuadFrame.pfb {Q : Quad} (qf : Q.QF) :
    ∀ b, PFrame Q.d Q.m (Q.p b)
  | true => qf.pfL
  | false => qf.pfS
variable {Q : Quad} {b : Bool}
private theorem rule_of {W : Ptr → Prop} {k : Nat} (f : AccountFrameAuto.StepFrame W k s s') :
    SymExec.SymFrame W s s' ∧ MathSpecs.StackStep s s' k := AccountFrameAuto.StepFrame.iff_symFrame.mp f
/-- Stack-only steps leave both the DEX and the market credit untouched. -/
private theorem md_stack (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : SymExec.SymFrame (fun _ => False) s s') : FinancialEffect s s' d m := financial_stack pf (f.to_memStackOr hHi)
/-- A write confined to portfolio memory leaves both credits untouched. -/
private theorem md_pfl (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s s' (inSpan p PflOff.size)) : FinancialEffect s s' d m :=
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hx hm))
/-- `FinancialEffect` together with the monotone stack pointer, so chained `omega` side goals close. -/
def Md (s s' : SvmState) (d m : Ptr) : Prop := FinancialEffect s s' d m ∧ s'.stackSp.toNat ≤ s.stackSp.toNat
private theorem Md.of_pair {k : Nat} {d m : Ptr} (h : MathSpecs.StackStep s s' k ∧ FinancialEffect s s' d m) :
    MathSpecs.StackStep s s' k ∧ Md s s' d m := ⟨h.1, h.2, h.1.2⟩
@[local svm_symexec_rule]
private theorem step_clock {α : Type} {k : UInt64 → SolanaM α} {r : α}
    (room : MathSpecs.StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ MathSpecs.StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩
theorem oracle_rule {β : Type} {mk cur : UInt64} {f : Unit → SolanaM β} {r : β}
    (h : (checkOracleFresh mk cur >>= f) s = .ok r s') : f () s = .ok r s' :=
  have ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure _ _⟩) h
  h
theorem oracle_ite {β : Type} {c : Prop} [Decidable c] {mk cur : UInt64} {k : Unit → SolanaM β} {r : β}
    (h : (if c then checkOracleFresh mk cur >>= k else k ()) s = .ok r s') : k () s = .ok r s' := by
  split at h
  all_goals first | exact oracle_rule h | exact h
private theorem alloc_rule {key : Ptr} {mid i : UInt64} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    MathSpecs.StackStep s s' 0 ∧ Md s s' Q.d Q.m ∧ i.toNat < 8 := by
  obtain ⟨hi, _, _, _, _, mem, hsp, _⟩ := findOrAllocLegSlot_pres (qf.pfb b) key mid h
  have st : MathSpecs.StackStep s s' 0 := PeelFrameAuto.StackStep.of_sp_eq 0 hsp
  exact ⟨st, ⟨md_pfl (qf.pfb b) hHi mem, st.2⟩, hi⟩
private theorem free_rule {i : UInt64} (qf : Q.QF) (hi : i.toNat < 8) (h : freeLegIfEmpty (Q.p b) i s = .ok () s') :
    MathSpecs.StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec (qf.pfb b) i hi s s' h
  exact ⟨PeelFrameAuto.StackStep.of_sp_eq 0 (freeLegIfEmpty_pres (qf.pfb b) hi h).2.2.2.2.2.2.1, .of_reads hd hm⟩
private theorem settle_rule {i cur rr : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8)
    (lo : 56 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : settleAndRefreshLeg d m p i cur false s = .ok rr s') :
    MathSpecs.StackStep s s' 56 ∧ Md s s' d m := by
  refine Md.of_pair ⟨(settleAndRefreshLeg_frame pf hi ⟨lo, hHi⟩ h).stack, ?_⟩
  exact settle_effect pf hi cur false rfl rfl rfl rfl ⟨lo, hHi⟩ h
private theorem md_wall (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x) (f : SymExec.SymFrame W s s') :
    FinancialEffect s s' d m :=
  have mem : MemBelowSpOr s s' W := f.mem
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi fun x hx w => (hW x w).1 hx))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi fun x hx w => (hW x w).2 hx))
private theorem premium_rule {qty px mark oi : UInt64} (qf : Q.QF)
    (h : updatePremiumEwma Q.m qty px mark oi s = .ok () s') : MathSpecs.StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  have pf := qf.pfL
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact ⟨MathSpecs.StackStep.refl _ _, .of_mkt_eq rfl⟩)
      | (refine ⟨hstack, FinancialEffect.of_fields ?_⟩
         obtain ⟨vd, vm, -, dm, -⟩ := pf
         rw [show Market.read s' Q.m = _ from by svm_struct_update]
         exact MarketInsBufEq.refl _)
private theorem pfl_wall (pf : PFrame d m p) : ∀ x, inSpan p PflOff.size x →
    ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x := fun _ hx =>
  ⟨fun h => not_inSpan_of_spansDisjoint pf.dp hx h, fun h => not_inSpan_of_spansDisjoint pf.mp hx h⟩
private theorem sf_md (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop} {k : Nat}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x)
    (f : AccountFrameAuto.StepFrame W k s s') : MathSpecs.StackStep s s' k ∧ FinancialEffect s s' d m :=
  ⟨f.stack, md_wall pf hHi hW f.toSymFrame⟩
private theorem setCap_sf {c : UInt64} (qf : Q.QF) (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ MathSpecs.StackStep s s' 0 :=
  rule_of (((AccountFrameAuto.StepFrame.of_storeU64 h).to_region (qf.pfb b).vp (by decide)).weaken
    fun _ h => h.elim id False.elim)
private theorem addCap_sf {c r : UInt64} (qf : Q.QF) (h : (PortfolioHeader.add_capital (Q.p b) c) s = .ok r s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ MathSpecs.StackStep s s' 0 :=
  rule_of (((AccountFrameAuto.StepFrame.of_addU64AtErr h).to_region (qf.pfb b).vp (by decide)).weaken
    fun _ h => h.elim id False.elim)
private theorem spread_rule {qty px : UInt64} {clamp : Bool} (qf : Q.QF)
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    MathSpecs.StackStep s s' 16 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  have room : MathSpecs.StackRoom s 16 := ⟨hlo, hHi⟩
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_sf, addCap_sf]
  all_goals
    try subst hpost
    exact sf_md (qf.pfb b) hHi (W := fun x => inSpan (Q.p b) PflOff.size x ∨ inSpan (Q.p !b) PflOff.size x)
      (fun x hx => hx.elim (pfl_wall (qf.pfb b) x) (pfl_wall (qf.pfb !b) x)) (by svm_step_compose)
private theorem fee_rule {c : UInt64} (qf : Q.QF)
    (h : creditTradeFee Q.d Q.m c s = .ok () s') : MathSpecs.StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  refine ⟨hstack, FinancialEffect.of_fields ?_⟩
  rw [show Market.read s' Q.m = _ from by svm_struct_update]
  exact MarketInsBufEq.refl _
theorem postAdl_rule {a oi raw r : UInt64} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : postAdlRawAddU64 a oi raw s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 8 := by
  have room : MathSpecs.StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
theorem marginReq_rule {eff mark bps r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : computeMarginReq eff mark bps s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 16 := by
  have room : MathSpecs.StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
theorem sideCap_rule {oi rM rL a r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : sideCapAndRedU64 oi rM rL a s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 16 := by
  have room : MathSpecs.StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem requireIm_rule {fc cur : Ptr} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : requirePortfolioIm (Q.p b) fc cur s = .ok () s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 320 :=
  have ⟨hFresh, _⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨st, _⟩ := checkAllLegsFreshLoop_stepB (qf.pfb b) fc cur 0 true ⟨hlo, hHi⟩ hFresh
  ⟨⟨st.2.1, st.1.2, st.2.2⟩, st.1⟩
private theorem findLeg_rule {β : Type} {mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, _⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, e ▸ h2⟩
private theorem rawLeg_rule {i cur raw : UInt64} {side : Option UInt8} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : TypedKernelInvPfl.rawLegOp Q.m (Q.p b) i raw cur side s = .ok () s') :
    MathSpecs.StackStep s s' 40 ∧ Md s s' Q.d Q.m := by
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect (side := side) (qf.pfb b) hi ⟨lo, hHi⟩ h
  refine Md.of_pair ⟨(TypedKernelInvPfl.rawLeg_frame (side := side) (qf.pfb b) hi ⟨lo, hHi⟩ h).stack,
    FinancialEffect.of_fields ?_⟩
  rw [c.rm]
  exact MarketInsBufEq.refl _
private theorem credit_rule {i cur raw : UInt64} {side : UInt8} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') : MathSpecs.StackStep s s' 40 ∧ Md s s' Q.d Q.m :=
  rawLeg_rule (side := some side) qf hi lo hHi h
private theorem debit_rule {i cur raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') : MathSpecs.StackStep s s' 40 ∧ Md s s' Q.d Q.m :=
  rawLeg_rule (side := none) qf hi lo hHi h
private theorem mktWrite_rule {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β}
    (qf : Q.QF) (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, MathSpecs.StackStep s t 0 ∧ Md s t Q.d Q.m ∧ k t = .ok r s' := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  svm_symexec h 6
  refine ⟨_, hstack, ⟨FinancialEffect.of_fields ?_, hstack.2⟩, h⟩
  rw [show Market.read s₆ Q.m = _ from by svm_struct_update]
  exact MarketInsBufEq.refl _
private theorem setCap_rule {c : UInt64} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') : MathSpecs.StackStep s s' 0 ∧ Md s s' Q.d Q.m :=
  Md.of_pair ⟨(setCap_sf qf h).2, md_wall (qf.pfb b) hHi (pfl_wall (qf.pfb b)) (setCap_sf qf h).1⟩
private theorem bilat_rule {i j qty x y cur : UInt64} {req : Bool} (qf : Q.QF) (hi : i.toNat < 8) (hj : j.toNat < 8)
    (lo : 112 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p b) (Q.p !b) i j qty x y cur req s = .ok () s') :
    MathSpecs.StackStep s s' 112 ∧ Md s s' Q.d Q.m := by
  obtain ⟨u, _, _, _, _, _, _, _, _, fr, _, _, tail, -⟩ :=
    TypedKernelInvPfl.reduction_prefix (⟨by omega, hHi⟩ : MathSpecs.StackRoom s 32) h
  unfold TypedKernelInvPfl.reductionTail at tail
  obtain ⟨t1, st1, md1, rest⟩ := mktWrite_rule qf tail
  obtain ⟨_, t2, d1, d2⟩ := (bind_ok_iff ..).mp rest
  have f1 := fr.stack
  have ⟨a1, a2⟩ := (⟨f1.1, f1.2⟩ : _ ∧ _)
  have ⟨b1, b2⟩ := (⟨st1.1, st1.2⟩ : _ ∧ _)
  obtain ⟨sd1, md2⟩ := debit_rule qf hi (by omega) (by omega) d1
  have ⟨c1, c2⟩ := (⟨sd1.1, sd1.2⟩ : _ ∧ _)
  obtain ⟨sd2, md3⟩ := debit_rule (b := !b) qf hj (by omega) (by omega) d2
  have m0 : FinancialEffect s u Q.d Q.m := financial_stack qf.pfL (fr.to_memStackOr hHi)
  exact Md.of_pair ⟨KernelSpecs.stackStep_mono (((f1.trans st1).trans sd1).trans sd2) (by omega),
    ((m0.trans md1.1).trans md2.1).trans md3.1⟩
open Lean Elab Tactic Meta in
elab "mkt_close " pf:ident : tactic => withMainContext do
  let empty ← elabTerm (← `(fun (_ : Ptr) => False)) none
  evalTactic (← `(tactic| try simp only [Md] at *))
  let decls := (← getLCtx).decls.toList.filterMap id
  let frames := decls.filter fun decl => decl.type.isAppOfArity ``SymExec.SymFrame 3
  for decl in frames do
    let h := mkIdent decl.userName
    evalTactic (← `(tactic| have bound := ($h).spLe))
  for decl in frames do
    if ← isDefEq decl.type.getAppArgs[0]! empty then
      let h := mkIdent decl.userName
      evalTactic (← `(tactic| have step := md_stack $pf (by omega) $h))
  evalTactic (← `(tactic| constructor))
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let mut edges : Array (Expr × Expr) := #[]
    let rec collect (fuel : Nat) (proof type : Expr) : MetaM (Array (Expr × Expr)) := do
      match fuel with
      | 0 => return #[]
      | fuel + 1 =>
        if type.isAppOfArity ``And 2 then
          let left ← mkAppM ``And.left #[proof]
          let right ← mkAppM ``And.right #[proof]
          return (← collect fuel left type.getAppArgs[0]!) ++
            (← collect fuel right type.getAppArgs[1]!)
        if type.isAppOfArity ``FinancialEffect 4 then return #[(proof, type)]
        return #[]
    for decl in (← getLCtx) do
      if !decl.isImplementationDetail then
        edges := edges ++ (← collect 16 (mkFVar decl.fvarId) (← instantiateMVars decl.type))
    let rec chain (fuel : Nat) (current finish : Expr)
        (unused : Array (Expr × Expr)) : MetaM (Option Expr) := do
      match fuel with
      | 0 => return none
      | fuel + 1 =>
        for i in [:unused.size] do
          let (proof, type) := unused[i]!
          let args := type.getAppArgs
          if ← isDefEq args[0]! current then
            if ← isDefEq args[1]! finish then return some proof
            if let some tail ← chain fuel args[1]! finish
                (unused.extract 0 i ++ unused.extract (i + 1) unused.size) then
              return some (← mkAppM ``FinancialEffect.trans #[proof, tail])
        return none
    let args := target.getAppArgs
    if let some proof ← chain edges.size args[0]! args[1]! edges then
      goal.assign proof
      replaceMainGoal (← getGoals).tail!
    else throwError "No financial effect chain found"
  evalTactic (← `(tactic| omega))
private theorem open_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec +split h using [step_clock, oracle_rule, alloc_rule, settle_rule, spread_rule, postAdl_rule,
    deriveAdl_frame, closeCap_frame, marginReq_rule, setCap_rule, fee_rule, premium_rule, mktWrite_rule,
    credit_rule, requireIm_rule]
  all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by mkt_close pfL⟩
private theorem close_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec +split h using [step_clock, findLeg_rule, settle_rule, sideCap_rule, bilat_rule, spread_rule,
    requireIm_rule, free_rule]
  all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by mkt_close pfL⟩
private theorem m23_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  rcases hm with hm | hm
  all_goals
    svm_symexec h using [step_clock]
    replace h := oracle_ite h
    svm_symexec +split h using [findLeg_rule, alloc_rule, settle_rule, sideCap_rule, closeCap_frame, debit_rule,
      spread_rule, marginReq_rule, setCap_rule, fee_rule, premium_rule, credit_rule, requireIm_rule, free_rule]
    all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by mkt_close pfL⟩
private theorem core_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 1056)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  by_cases m0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact open_md qf room m0 h
  by_cases m1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact close_md qf room m1 h
  by_cases m23 : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3
  · exact m23_md qf room m23 h
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  cases h
private theorem core_rule {args : Ptr} (qf : Q.QF) (lo : 1056 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore Q.d Q.m (Q.p b) (Q.p !b) args s = .ok () s') : MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  cases b
  · exact core_md (Q := ⟨Q.d, Q.m, fun c => cond c (Q.p false) (Q.p true)⟩) qf.swap ⟨lo, hHi⟩ h
  · exact core_md qf ⟨lo, hHi⟩ h
theorem legCap_rule {mid : UInt64} {side : UInt8} {r : UInt64} (hSp : MathSpecs.StackRoom s 8)
    (h : legCloseCapU64 m p mid side s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ MathSpecs.StackStep s s' 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_rule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem ms_of_mem (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {k : Nat}
    (mem : SymExec.MemBelowSpOr s t (fun _ => False)) (st : MathSpecs.StackStep s t k) :
    MathSpecs.StackStep s t k ∧ Md s t Q.d Q.m := ⟨st, financial_stack qf.pfL (mem.to_memStackOr hHi), st.2⟩
private theorem MS.trans {k n : Nat} {u : SvmState} (a : MathSpecs.StackStep s t k ∧ Md s t Q.d Q.m)
    (b : MathSpecs.StackStep t u n ∧ Md t u Q.d Q.m) : MathSpecs.StackStep s u (k + n) ∧ Md s u Q.d Q.m :=
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, Nat.le_trans b.2.2 a.2.2⟩
private theorem MS.mono {k n : Nat} (a : MathSpecs.StackStep s t k ∧ Md s t Q.d Q.m) (h : k ≤ n) :
    MathSpecs.StackStep s t n ∧ Md s t Q.d Q.m := ⟨KernelSpecs.stackStep_mono a.1 h, a.2⟩
private theorem sub_md {sub : Ptr} {md : UInt8} {q : UInt64} {α : Type} {k : Unit → SolanaM α} {r : α}
    {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat)
    (hR : 1056 ≤ s.stackSp.toNat)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore Q.d Q.m (Q.p b) (Q.p !b) sub >>= k) s = .ok r t) :
    ∃ s', k () s' = .ok r t ∧ MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have mem : MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have a : MathSpecs.StackStep s s₂ 0 ∧ Md s s₂ Q.d Q.m :=
    ⟨hstack, financial_stack qf.pfL (mem.to_memStackOr h0), hstack.2⟩
  have st := hstack
  unfold MathSpecs.StackStep at st
  have c := core_rule (b := b) qf (by omega) (by omega) hc
  exact ⟨s', run, MS.mono (MS.trans a c) (by omega)⟩
private def tailJp (d m pB pS sub : Ptr) (rem2 : UInt64) : SolanaM Unit :=
  if rem2 > 0 then do
    TradeArgs.set_mode sub 0
    TradeArgs.set_qty sub rem2
    tradeCore d m pB pS sub
  else pure ()
private def nettedTail (d m pB pS sub : Ptr) (mid rem1 : UInt64) : SolanaM Unit :=
  if rem1 > 0 then do
    let remS ← legCloseCapU64 m pS mid SIDE_LONG
    let remB ← legCloseCapU64 m pB mid SIDE_SHORT
    if remS > 0 then do
      TradeArgs.set_mode sub 2
      TradeArgs.set_qty sub (if rem1 < remS then rem1 else remS)
      tradeCore d m pS pB sub
      tailJp d m pB pS sub (rem1 - if rem1 < remS then rem1 else remS)
    else if remB > 0 then do
      TradeArgs.set_mode sub 3
      TradeArgs.set_qty sub (if rem1 < remB then rem1 else remB)
      tradeCore d m pB pS sub
      tailJp d m pB pS sub (rem1 - if rem1 < remB then rem1 else remB)
    else tailJp d m pB pS sub rem1
  else tailJp d m pB pS sub rem1
private theorem jp_md {sub : Ptr} {rem2 : UInt64} {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 1056 ≤ s.stackSp.toNat)
    (h : tailJp Q.d Q.m (Q.p true) (Q.p false) sub rem2 s = .ok () s') :
    MathSpecs.StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  unfold tailJp at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, hp, q⟩ := sub_md (k := pure) (b := true) (s0 := s0) qf hSub h0 hs hR
      (by simpa only [bind_pure, Bool.not_true] using h)
    cases hp
    exact q
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨MathSpecs.StackStep.refl _ _, FinancialEffect.of_reads rfl rfl, Nat.le_refl _⟩
private theorem tail_md {sub : Ptr} {mid rem1 : UInt64} {s0 : SvmState} (qf : Q.QF)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 2128 ≤ s.stackSp.toNat)
    (h : nettedTail Q.d Q.m (Q.p true) (Q.p false) sub mid rem1 s = .ok () s') :
    MathSpecs.StackStep s s' 2128 ∧ Md s s' Q.d Q.m := by
  unfold nettedTail at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · have hR3 : MathSpecs.StackRoom s 16 := ⟨by omega, by omega⟩
    svm_symexec h 2 using [legCap_rule]
    have q3b := ms_of_mem qf (by omega) hframe.mem hstack
    have ⟨a4l, a4r⟩ := q3b.1
    have finish {b : Bool} {md : UInt8} {q r2 : UInt64}
        (hSubRun : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
          tradeCore Q.d Q.m (Q.p b) (Q.p !b) sub >>= fun _ =>
          tailJp Q.d Q.m (Q.p true) (Q.p false) sub r2) s₂ = .ok () s') :
        MathSpecs.StackStep s s' 2128 ∧ Md s s' Q.d Q.m := by
      obtain ⟨s4, hJp, q4⟩ := sub_md (b := b) (s0 := s0) qf hSub h0 (by omega) (by omega) hSubRun
      have ⟨a5l, a5r⟩ := q4.1
      exact MS.mono (MS.trans q3b (MS.trans q4 (jp_md qf hSub h0 (by omega) (by omega) hJp))) (by omega)
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · exact finish (b := false) h
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · exact finish (b := true) h
    · exact MS.mono (MS.trans q3b (jp_md qf hSub h0 (by omega) (by omega) h)) (by omega)
  · exact MS.mono (jp_md qf hSub h0 hs (by omega) h) (by omega)
private theorem netted_md {args : Ptr} (qf : Q.QF) (room : MathSpecs.StackRoom s 3368)
    (h : tradeNettedCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    MathSpecs.StackStep s s' 3368 ∧ Md s s' Q.d Q.m := by
  have hHi := room.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCap_rule]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have q2 := ms_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack
  obtain ⟨s3, q3, h⟩ : ∃ s3, (MathSpecs.StackStep s s3 1112 ∧ Md s s3 Q.d Q.m) ∧ (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have q2f := ms_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have ⟨a2l, a2r⟩ := hstack
      have r1 := room.1
      exact ⟨s3, MS.mono (MS.trans q2f (core_rule (b := false) qf (by omega) (by omega) hPos)) (by omega), h⟩
    · exact ⟨s₆, MS.mono q2 (by omega), h⟩
  have r1 := room.1
  have ⟨a3l, a3r⟩ := q3.1
  exact MS.mono (MS.trans q3 (tail_md (sub := subArgs) (s0 := s) qf hSub hHi (by omega) (by omega) h)) (by omega)
theorem owned_valid {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) : SpanValid (b.dataPtr i.val) sz :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span o.nd (Nat.le_add_right_of_le o.fits)) o.nd
theorem owned_quad {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) := by
  have disj {i j : Fin n} {u v : UInt64} {p q : UInt32} (a : Owned b i u p) (z : Owned b j v q) (ne : i ≠ j) :=
    b.lift_disj_data ne a.nd z.nd a.fits z.fits
  exact ⟨⟨owned_valid dex, owned_valid mkt, owned_valid left, disj dex mkt dm, disj dex left dl, disj mkt left ml⟩,
    ⟨owned_valid dex, owned_valid mkt, owned_valid right, disj dex mkt dm, disj dex right dr, disj mkt right mr⟩,
    disj left right lr⟩
private theorem pure_ite_bind' {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right
theorem core_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeCore d m pL pS args s = .ok () s') :
    MathSpecs.StackStep s s' 3368 ∧ Md s s' d m :=
  have c := core_md (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨by omega, hHi⟩ h
  ⟨KernelSpecs.stackStep_mono c.1 (by decide), c.2⟩
theorem netted_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeNettedCore d m pL pS args s = .ok () s') :
    MathSpecs.StackStep s s' 3368 ∧ Md s s' d m :=
  netted_md (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨hlo, hHi⟩ h
theorem trade_md (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (qf : QuadFrame ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
      ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)) :
    FinancialEffect ((fullBundle hB w.progId).sPreCpi hCpi) sPost ((fullBundle hB w.progId).dataPtr 0)
      ((fullBundle hB w.progId).dataPtr 1) ∧
    (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1)).dex =
      readPubkey ((fullBundle hB w.progId).sPreCpi hCpi)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (fullBundle hB w.progId).specs 0)) := by
  let b := fullBundle hB w.progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold Core.TradeAndLiqOps.TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  refine ⟨?_, hkey⟩
  have hLo : 3456 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 3456 ≤ STACK_MEM_HI.toNat)
  have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, hRun⟩ := pure_ite_bind' hRun
  have qf' : QuadFrame (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4)) := qf
  svm_symexec +split hRun using [core_top, netted_top]
  all_goals
    have mem0 : SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) := by svm_frame_close
    have p0 : FinancialEffect (b.sPreCpi hCpi) s₁₅ (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) := financial_stack qf'.pfL (mem0.to_memStackOr hHi)
    first
      | exact p0.trans htradeCore_1.1
      | exact p0.trans htradeNettedCore_1.1

theorem qf_cond {d m pL pS : Ptr} (tl : Bool) (qf : QuadFrame d m pL pS) :
    QuadFrame d m (cond tl pL pS) (cond tl pS pL) := tl.casesOn qf.swap qf
theorem md_dispatch {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8} (tl : Bool) (qf : QuadFrame d m pL pS)
    (lo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () s') : Md s s' d m := by
  rcases TypedTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  · exact (netted_top (qf_cond tl qf) lo hHi run).2
  · exact (core_top (qf_cond tl qf) lo hHi run).2
theorem settleMatcherLoop_induct {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (P : UInt64 → SvmState → SvmState → Prop)
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hBase : ∀ (idx : UInt64) (st : SvmState), ¬ (idx < MAX_LEGS ∧ idx < st.readU64 (ctxBuf + 24)) → P idx st st)
    (hStep : ∀ (idx : UInt64) (hi8 : idx < MAX_LEGS) (hikNat : idx.toNat < k.toNat)
      (st s5 corePost : SvmState) (mode : UInt8) (price qty : UInt64)
      (qfBase : QuadFrame (b.dataPtr 0) (b.dataPtr (6 + idx.toNat)) (b.dataPtr 1) (b.dataPtr 3)),
      st.readU64 (ctxBuf + 8) = mktArr → st.readU64 (ctxBuf + 32) = argsBuf →
      st.readU64 (mktArr + UInt64.ofNat (idx.toNat * 8)) = b.slotPtr (6 + idx.toNat) →
      st.readU8 (st.readU64 (ctxBuf + 0) + (2 + idx * 18)) = mode →
      price = st.readU64 (st.readU64 (ctxBuf + 16) + 16 + idx * 16 + 0) →
      qty = st.readU64 (st.readU64 (ctxBuf + 16) + 16 + idx * 16 + 8) →
      0 < price →
      s5 = ((((st.writeU64 (argsBuf + 0) (AccountView.keyPtr (b.slotPtr (6 + idx.toNat)))).writeU64
        (argsBuf + 8) mode.toUInt64).writeU8 (argsBuf + 9)
        (if st.readU64 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 10)) != 0 then 1 else 0)).writeU64
        (argsBuf + 16) qty).writeU64 (argsBuf + 24) price →
      s5.readU8 (argsBuf + TradeArgs.allowWideCloseOff) =
        (if st.readU64 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 10)) != 0 then 1 else 0) →
      s5.readU64 (argsBuf + TradeArgs.execPriceOff) = price →
      3368 ≤ s5.stackSp.toNat → s5.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Dex.read s5 (b.dataPtr 0) = Dex.read st (b.dataPtr 0) ∧
        Market.read s5 (b.dataPtr (6 + idx.toNat)) = Market.read st (b.dataPtr (6 + idx.toNat)) ∧
        PortfolioHeader.read s5 (b.dataPtr 1) = PortfolioHeader.read st (b.dataPtr 1) ∧
        PortfolioHeader.read s5 (b.dataPtr 3) = PortfolioHeader.read st (b.dataPtr 3) →
      (if mode == 4 then tradeNettedCore (b.dataPtr 0) (b.dataPtr (6 + idx.toNat))
          (cond (st.readU8 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 1)) != 0) (b.dataPtr 1) (b.dataPtr 3))
          (cond (st.readU8 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 1)) != 0) (b.dataPtr 3) (b.dataPtr 1)) argsBuf
        else tradeCore (b.dataPtr 0) (b.dataPtr (6 + idx.toNat))
          (cond (st.readU8 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 1)) != 0) (b.dataPtr 1) (b.dataPtr 3))
          (cond (st.readU8 (st.readU64 (ctxBuf + 0) + (2 + idx * 18 + 1)) != 0) (b.dataPtr 3) (b.dataPtr 1)) argsBuf)
        s5 = .ok () corePost →
      MemBelowBoundOr (argsBuf.toNat + 32) st corePost (b.inDirtyDataSlots [0, 6 + idx.toNat, 1, 3]) →
      P (idx + 1) corePost sEnd → P idx st sEnd)
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    P i s sEnd := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases TypedTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize hMode : s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨hPriceRead, hQtyRead, hP1, -, -, -, -, -, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have qfBase := owned_quad dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, _⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
      have hStackRd (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hpo := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
        refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hTotMem (by omega) (by omega) fun x hx h => ?_
        obtain ⟨j, -, nd, hj⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        have := (b.slot_info nd).1
        simp only [inSpan, UInt64.reduceToNat] at hx
        unfold inSlotFull inSpanNat at hj
        omega
      have recH := ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1)
        (Nat.le_trans q.frame.stack.2 (by omega)) ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right hMkt
        (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2)) hOk
      exact hStep i hi8 hikNat s s₅ corePost mode price qty qfBase hCtx1 hCtx4
        (hRd i.toNat (Nat.le_refl _) hikNat) hMode hPriceRead hQtyRead hP1
        (by rw [hs₅, hs₄, hs₃, hs₂, hs₁]) (by svm_frame_close) (by svm_frame_close)
        (by omega) (by omega) ⟨hQuad16.1, hQuad16.2.1, hQuad16.2.2.1, hQuad16.2.2.2.1⟩ run hTotMem recH
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      exact hBase i _ (fun g => hik g.2)
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    exact hBase i _ (fun g => hi8 g.1)

theorem settleDelta {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    ∀ j : Nat, j < k.toNat → FinancialEffect s sEnd (b.dataPtr 0) (b.dataPtr (6 + j)) := by
  refine settleMatcherLoop_induct b
    (fun _ st st' => ∀ j : Nat, j < k.toNat → FinancialEffect st st' (b.dataPtr 0) (b.dataPtr (6 + j)))
    hiLe hkLe hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi hCtx1 hCtx3 hCtx4 dex left right hMkt hRd
    (fun _ _ _ _ _ => FinancialEffect.of_reads rfl rfl) ?_ hOk
  intro idx _ hikNat st s5 corePost _ _ _ qfBase _ _ _ _ _ _ _ _ _ _ hLo5 hHi5 hQuad run hTotMem recH j hj
  have md := md_dispatch _ qfBase hLo5 hHi5 run
  have first : FinancialEffect st corePost (b.dataPtr 0) (b.dataPtr (6 + j)) := by
    by_cases eq : j = idx.toNat
    · subst j
      have f := md.1
      change SettleEffect _ _ at f ⊢
      rw [hQuad.2.1] at f
      exact f
    · have o := hMkt j hj
      have clean : ∀ x : Ptr, inSpanNat (b.dataPtr (6 + j)) Market.size.toNat x → corePost.mem x = st.mem x :=
        fun x hx => cleanSlotData b
          ((hTotMem.to_memStackOr (by omega)).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
          o.nd (by simp +arith [eq]) o.fits hx
      have oth := Market.read_eq_of_mem_agree (s1 := st) (s2 := corePost) (owned_valid o) fun x hx => (clean x hx).symm
      exact FinancialEffect.of_mkt_eq oth
  exact first.trans (recH j hj)



open LeanSVM.Math LeanSVM.CPI CpiInvokeAuto Classical

theorem op23_setup' {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
    {f : Ptr → Ptr → Ptr → SolanaM α} (hSp : s.stackSp = STACK_MEM_HI)
    (h : (do
      let curSlot ← Core.Kernels.getClockSlot
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← PortfolioHeader.get_capital lp)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 seq
      storeU64 ctxBuf 0 a0
      storeU64 ctxBuf 8 a1
      storeU64 ctxBuf 16 a2
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k8.toUInt64
      storeU64 ctxBuf 48 curSlot
      f mktArr reqBuf ctxBuf) s = .ok r t) :
    ∃ mktArr reqBuf ctxBuf u, f mktArr reqBuf ctxBuf u = .ok r t ∧
      u.stackSp = ctxBuf ∧ u.cpiHandler = s.cpiHandler ∧
      STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 0) = a0 ∧ u.readU64 (ctxBuf + 8) = a1 ∧ u.readU64 (ctxBuf + 24) = mktArr ∧
      u.readU64 (ctxBuf + 32) = reqBuf ∧ u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  have hRoom : MathSpecs.StackRoom s 576 := by
    rw [MathSpecs.StackRoom, hSp]
    decide
  svm_symexec h
  have hsp : s₁₆.stackSp = ctxBuf ∧ s₁₆.cpiHandler = s₁.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, s₁₆, h, hsp.1, hsp.2.trans hgetClockSlot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [← hSp]
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals try svm_frame_close
  all_goals
    have e2 : s₂.stackSp.toNat = mktArr.toNat := congrArg (fun t => t.stackSp.toNat) hs₂
    have e3 : s₃.stackSp.toNat = reqBuf.toNat := congrArg (fun t => t.stackSp.toNat) hs₃
    have h1 := hSp ▸ hF₁.spLe
    have h2 := hstack.1
    rw [hsp.1, hSp] at h2
    omega

structure MatcherPrefixCtx {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas sg ix) (post : SvmState)
    (k8 : UInt8) (mcAcct : ChainAcct) (mktArr reqBuf ctxBuf argsBuf : Ptr)
    (sPrepCpi afterCpi settlePre : SvmState) : Prop where
  hkByte : k8 = (serializeTxWithCpi c metas sg ix pid hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB pid).specs + 8 + 1)
  hk1Nat : 1 ≤ k8.toUInt64.toNat
  hk8Nat : k8.toUInt64.toNat ≤ 8
  hMLen : 6 + k8.toUInt64.toNat ≤ metas.length
  dex : Owned (fullBundle hB pid) ⟨0, by omega⟩ Dex.size MAGIC_DEX
  taker : Owned (fullBundle hB pid) ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  lp : Owned (fullBundle hB pid) ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  hNd4 : (fullBundle hB pid).nonDup ⟨4, by omega⟩ = true
  hNd5 : (fullBundle hB pid).nonDup ⟨5, by omega⟩ = true
  hWr5 : metaIsWritable metas ((fullBundle hB pid).key ⟨5, by omega⟩) = true
  hProg4Ne : (fullBundle hB pid).key ⟨4, by omega⟩ ≠ pid
  h5Ge : ACC_MEM_LO.toNat ≤ ((fullBundle hB pid).slotPtr 5).toNat
  h5NW : ((fullBundle hB pid).slotPtr 5).toNat + 88 +
    ((fullBundle hB pid).acct ⟨5, by omega⟩).data.size < 2 ^ 64
  hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ ((fullBundle hB pid).acct ⟨5, by omega⟩).data.size
  hMcSome : c.accts ((fullBundle hB pid).key ⟨5, by omega⟩) = some mcAcct
  hMcOwnEq : mcAcct.owner = (fullBundle hB pid).key ⟨4, by omega⟩
  hPrepHdl : sPrepCpi.cpiHandler = hCpi
  hPrepMem : MemStackOr (fullBundle hB pid).sPre sPrepCpi ((fullBundle hB pid).inDirtySlots [])
  hPrepReq : sPrepCpi.mem reqBuf = 2
  hReqFit : reqBuf.toNat + 416 ≤ STACK_MEM_HI.toNat
  hPrepSpLo : 257 ≤ sPrepCpi.stackSp.toNat
  hPrepSpHi : sPrepCpi.stackSp.toNat ≤ reqBuf.toNat
  hCpiBranch :
    (∃ (h6k : 6 + k8.toUInt64.toNat < metas.length),
      (fullBundle hB pid).nonDup ⟨6 + k8.toUInt64.toNat, h6k⟩ = true ∧
      cpiCallMatcher ((fullBundle hB pid).slotPtr 4) ((fullBundle hB pid).slotPtr 5)
        ((fullBundle hB pid).slotPtr (6 + k8.toUInt64.toNat)) ((fullBundle hB pid).slotPtr 3)
        reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () afterCpi) ∨
    cpiCallMatcher ((fullBundle hB pid).slotPtr 4) ((fullBundle hB pid).slotPtr 5) 0 0
      reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi = .ok () afterCpi
  hMag : (MatcherRetHeader.read afterCpi ((fullBundle hB pid).dataPtr 5)).magic = MAGIC_MRET
  hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat
  hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat
  hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat
  hSpLo : (8 - 0) * 3368 ≤ settlePre.stackSp.toNat
  hSpHi : settlePre.stackSp.toNat ≤ argsBuf.toNat
  hSettleStack : MemBelowBoundOr (ctxBuf.toNat + 40) afterCpi settlePre (fun _ => False)
  hSettleMemPre : MemStackOr (fullBundle hB pid).sPre settlePre ((fullBundle hB pid).inDirtySlots [5])
  hSettleC1 : settlePre.readU64 (ctxBuf + 8) = mktArr
  hSettleC3 : settlePre.readU64 (ctxBuf + 24) = k8.toUInt64
  hSettleC4 : settlePre.readU64 (ctxBuf + 32) = argsBuf
  mkts : ∀ j : Nat, (hj : j < k8.toUInt64.toNat) →
    Owned (fullBundle hB pid) ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET
  hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
    settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB pid).slotPtr (6 + j)
  hTail : settleMatcherOffersLoop ((fullBundle hB pid).dataPtr 0) ((fullBundle hB pid).dataPtr 1)
    ((fullBundle hB pid).dataPtr 3) ctxBuf 0 settlePre = .ok () post

theorem op23_tail_ext {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
    {f : Ptr → SolanaM α} (hRoom : MathSpecs.StackRoom s 80) (hCtx : s.stackSp.toNat + 256 = ctxBuf.toNat)
    (hHi : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h : (do
      Core.TradeAndLiqOps.validateMatcherHeader mc seq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 a0
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 a3
      storeU64 freshCtx 32 a4
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 b0
      storeU64 ctxBuf 8 mktArr
      storeU64 ctxBuf 16 mc
      storeU64 ctxBuf 24 k
      storeU64 ctxBuf 32 argsBuf
      f argsBuf) s = .ok r t) :
    (MatcherRetHeader.read s mc).magic = MAGIC_MRET ∧ (MatcherRetHeader.read s mc).status = 0 ∧
    (MatcherRetHeader.read s mc).seq = seq ∧
    ∃ argsBuf u, f argsBuf u = .ok r t ∧ u.stackSp.toNat = argsBuf.toNat ∧ argsBuf.toNat + 336 = ctxBuf.toNat ∧
      MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧
      u.readU64 (ctxBuf + 0) = b0 ∧ u.readU64 (ctxBuf + 16) = mc ∧ u.readU64 (ctxBuf + 8) = mktArr ∧
      u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf := by
  svm_symexec h using [Core.TradeAndLiqOps.validateMatcherHeader]
  have hSp : s₁₃.stackSp = argsBuf ∧ s₆.stackSp.toNat = freshCtx.toNat := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨hreq.1.1, hreq.1.2, hreq.2, argsBuf, s₁₃, h, by rw [hSp.1], by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals svm_frame_close

theorem matcher_prefix_ext {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () sPost) :
    ∃ k8 mcAcct mktArr reqBuf ctxBuf argsBuf sPrepCpi afterCpi settlePre,
      MatcherPrefixCtx (pid := pid) (hCpi := hCpi) hB sPost
        k8 mcAcct mktArr reqBuf ctxBuf argsBuf sPrepCpi afterCpi settlePre ∧
      2 + k8.toUInt64.toNat * 18 ≤ ix.size ∧
      5600 + (8 - 0) * 3368 ≤ settlePre.stackSp.toNat ∧
      settlePre.readU64 (ctxBuf + 0) = afterAccsPtr ACC_MEM_LO (fullBundle hB pid).specs + 8 ∧
      settlePre.readU64 (ctxBuf + 16) = (fullBundle hB pid).dataPtr 5 := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid hCpi) ACC_MEM_LO
      (fullBundle hB pid).specs (UInt64.ofNat ix.size) := (fullBundle hB pid).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB pid).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [Core.Kernels.pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize hkByte : (serializeTxWithCpi c metas signers ix pid hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB pid).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_3 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hIxFit : 2 + k8.toUInt64.toNat * 18 ≤ ix.size := by
    have hEn := UInt64.le_iff_toNat_le.mp hreq_3
    have hB2 := hB.2.1
    u64_arith
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB pid
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB pid i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hWr5 : metaIsWritable metas (b.key contextSlot) = true :=
    (b.slot_info hNd5).2.2.2.2.2.2.2.2.1.mp fun h => hrequireWritable_3 h
  have hProg4Ne : b.key programSlot ≠ pid := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  rw [hSpLen] at hRun
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, _, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB pid (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiBranch, hCpiSp', hAfterMem, hAfterStack⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ (h6k : 6 + k8.toUInt64.toNat < metas.length),
          b.nonDup ⟨6 + k8.toUInt64.toNat, h6k⟩ = true ∧
          cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr (6 + k8.toUInt64.toNat)) (b.slotPtr 3) reqBuf
            (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      have hNdExtra := nonDup_of_marker_above hB pid (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      have hBr' := hBr
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr'
      have hMC := matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr'
      exact ⟨sAfter, hJp, Or.inl ⟨by omega, hNdExtra, hBr⟩, hMC.1, hMC.2.1, hMC.2.2.1⟩
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have hBr' := hBr
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr'
      have hMC := matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr'
      exact ⟨sAfter, hJp, Or.inr hBr, hMC.1, hMC.2.1, hMC.2.2.1⟩
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, _, _, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack,
    hSettleC0, hSettleC2, hSettleC1, hSettleC3, hSettleC4⟩ :=
    op23_tail_ext ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5]) :=
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  exact ⟨k8, mcAcct, mktArr, reqBuf, ctxBuf, argsBuf, sPrepCpi, afterCpi, settlePre,
    ⟨hkByte.symm, hk1Nat, hk8Nat, hMLen, dex, taker, lp, hNd4, hNd5, hWr5, hProg4Ne,
      h5Ge, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h5NW, hMcSz, hMcSome, hMcOwnEq,
      hPrepHdl.trans hBefHdl, hPrepMem, hPrepReq, by omega, by omega, by omega,
      hCpiBranch, hMag, by omega, by omega, hMktHi, by omega, by omega, hSettleStack, hSettleMemPre,
      hSettleC1, hSettleC3, hSettleC4, fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2, hSettleMktArr, hTail⟩,
    hIxFit, by omega, hSettleC0, hSettleC2⟩

theorem matcher_prefix {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () sPost) :
    ∃ k8 mcAcct mktArr reqBuf ctxBuf argsBuf sPrepCpi afterCpi settlePre,
      MatcherPrefixCtx (pid := pid) (hCpi := hCpi) hB sPost
        k8 mcAcct mktArr reqBuf ctxBuf argsBuf sPrepCpi afterCpi settlePre := by
  obtain ⟨k8, mc, mktArr, reqBuf, ctxBuf, argsBuf, sPrep, after, settle, hCtx, _⟩ :=
    matcher_prefix_ext hB hPol hRun
  exact ⟨k8, mc, mktArr, reqBuf, ctxBuf, argsBuf, sPrep, after, settle, hCtx⟩

private theorem matcher_effect (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (k : Nat) (len : 6 + k ≤ metas.length),
      k = ((serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
        (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1)).toNat ∧
      0 < k ∧ k ≤ 8 ∧
      ∀ (j : Nat) (hj : j < k), ∃ m1 m2 : ChainAcct,
        c.accts ((fullBundle hB w.progId).key ⟨6 + j, by omega⟩) = some m1 ∧
        (commitTx c metas signers sPost).accts
          ((fullBundle hB w.progId).key ⟨6 + j, by omega⟩) = some m2 ∧
        InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 := by
  obtain ⟨k8, _, mktArr, _, ctxBuf, argsBuf, _, _, settlePre,
    hkByte, hk1Nat, hk8Nat, hMLen, dex, taker, lp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hArgsFit, hCtxMkt, hMktHi, hSpLo, hSpHi, _, hSettleMemPre, hSettleC1, hSettleC3, hSettleC4,
    mkts, hSettleMktArr, hTail⟩ := matcher_prefix hB hPol run
  let b := fullBundle hB w.progId
  obtain ⟨_, _, _, _, hLoopMem, _, _⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre)
      (Nat.zero_le _) hk8Nat hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
      hSettleC1 hSettleC3 hSettleC4 dex taker lp mkts (fun j _ => hSettleMktArr j) hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr
    (Nat.le_trans hArgsFit (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans hCtxMkt (Nat.le_trans (Nat.le_add_right _ _) hMktHi)))) hLoopMem
  have loop := settleDelta b (i := 0) (k := k8.toUInt64) (s := settlePre)
    (Nat.zero_le _) hk8Nat hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
    hSettleC1 hSettleC3 hSettleC4 dex taker lp mkts (fun j _ => hSettleMktArr j) hTail
  have hkEq : k8.toUInt64.toNat = ((serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1)).toNat :=
    (UInt8.toNat_toUInt64 k8).trans (congrArg UInt8.toNat hkByte)
  have hkPos : 0 < k8.toUInt64.toNat := by omega
  refine ⟨k8.toUInt64.toNat, hMLen, hkEq, hkPos, hk8Nat, fun j hj => ?_⟩
  have market : Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET := mkts j hj
  have memory := hSettleMemPre.trans_union hLoopStack
  have hNe5 : (6 + j : Nat) ∉ [5] := fun h => absurd (List.mem_singleton.mp h) (by omega)
  have hdr := hdr_unchanged_of_memStackOr_dirtyDataSlots b memory market.nd hNe5
  have rb := (TxCommitFrame.readback_of_header (b := b) ⟨market.nd, market.wr⟩ hdr).1
  have after := rb.readStruct (svm_codec Market) market.fits
  have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
  have sm : AccMemUnchanged b.sPre settlePre (b.dataPtr (6 + j)) Market.size :=
    fun _ hx => (cleanSlotData b hSettleMemPre market.nd hNe5 market.fits hx).symm
  have ov := owned_valid market
  have sameM : Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) :=
    Market.read_eq_of_mem_agree (s1 := b.sPre) (s2 := settlePre) ov sm
  have effect := loop j hj
  change SettleEffect _ _ at effect
  rw [sameM] at effect
  obtain ⟨ins, buf⟩ := effect_shapes effect before.symm after
  exact ⟨b.acct ⟨6 + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) hMLen⟩, _,
    market.old, rb.lookup, ins, buf⟩

end FinancialTrade

namespace FinancialLiquidation

open FinancialTrade TypedTradeWire2 TypedLiqMode1 TypedLiqPhases TypedLiqId TypedLiqEnv4 TypedKernelInvPfl
open Core.TradeAndLiqOps LeanSVM.Math LeanSVM.CPI LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.SplTokenSpecs
open TypedTradeWire2 (DirtyData size_le slot_avoid)

private theorem fee_cpi_facts {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave w.progId hCpi)
    (hi : slotIdx.toNat < 8) (room : MathSpecs.StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    Market.read sFee (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1) ∧
    (∀ j : Fin 7, j = 3 ∨ j = 5 → (b.acct j).owner = w.progId → (b.acct j).data.size = MktOff.size.toNat →
      ∀ x, (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
      sFee.mem x = b.sPre.mem x) := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  have preKeep {t : SvmState}
      (frame : MemStackOr b.sPre t (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))))
      (j : Fin 7) (hj : j = 3 ∨ j = 5) (x : Ptr)
      (hx : inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x) : t.mem x = b.sPre.mem x :=
    mem_clean (ds0 := [0, 1, 2]) (ds1 := []) (frame.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun
      (Or.inl (hj.elim (fun h => h ▸ by decide) fun h => h ▸ by decide)) (Nat.le_refl _) hx
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe run with
    ⟨-, rfl⟩ | ⟨_, sD, _, _, ctxD, _, _, _, _, _, _, _, _, runtime, hspD, hCPI⟩
  · exact ⟨rfl, fun j hj _ _ x hx =>
      preKeep prefixFrame j hj x (TypedVaultWire.span_owner_or_data_sub_slot b (hnd j) hx)⟩
  · have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have caller : sD.callerProgramId = pubkeyToBytes w.progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [caller, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    obtain ⟨tok, -, -⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have mktOf (mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat)) :
        Market.read sFee (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1) := by
      have eM := Market.read_eq_of_memStackOr pf.vm mem fun _ hx =>
        have r := FrameAuto.slot_data_span (b := b) (i := 1) (hnd 1)
          (Nat.le_add_right_of_le (size_le accounts.hM accounts.szM))
        slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 1 (hnd 1)) (by decide)
          ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) ∘ Or.imp_left Or.inr
      exact eM.trans ctxD.rm
    rcases tok with tok | tok
    · let slots : TxCommitFrame.TransferSlots b :=
        ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, tok⟩
      have ctx := TransferContext.of_bundle slots frameD
      obtain ⟨transferPost, -, -, -, -⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      obtain ⟨-, -, -, -, lenSrc, lenDst, -⟩ := transferPost.pre
      have src := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have dst := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      exact ⟨mktOf fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) transferPost.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h)),
        fun j hj _ hsz => False.elim ((by decide : (165 : Nat) ≠ MktOff.size.toNat)
          ((hj.elim (· ▸ dst) (· ▸ src)).symm.trans hsz))⟩
    · obtain ⟨-, -, -, transferFrame, keep, -, -⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) caller (runtime.3.trans hMP.3) hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans tok) hCPI
      exact ⟨mktOf fun x hx => transferFrame x (Nat.le_of_not_lt fun h => hx (.inr (.inr h)))
          fun h => hx (.inr (.inl h)),
        fun j hj hown _ x hx => (keep j (((hdr j).2.1.trans hown).symm ▸ w.hProgNe2022) x hx).trans
          (preKeep frameD j hj x (TypedVaultWire.span_owner_or_data_sub_slot b (hnd j) hx))⟩

theorem fee_market_eq {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave w.progId hCpi)
    (hi : slotIdx.toNat < 8) (room : MathSpecs.StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) : Market.read sFee (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1) :=
  (fee_cpi_facts accounts pf hnd hPol hi room cert capital lockedMm hMP hLe hVM run).1

theorem fee_token_slot_keep {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64} {post : SvmState}
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave w.progId hCpi)
    (hi : slotIdx.toNat < 8) (room : MathSpecs.StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee)
    (j : Fin 7) (hj : j = 3 ∨ j = 5) (a : ChainAcct) (old : c.accts (b.key j) = some a)
    (live : isLiveMktAcct w.progId a)
    (tailKeep : ∀ x, inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x →
      post.mem x = sFee.mem x) :
    ∃ a', (commitTx c metas signers post).accts (b.key j) = some a' ∧ a'.data = a.data := by
  have preAccount : b.acct j = a := acctOrEmpty_eq_of_lookup old
  have keep := (fee_cpi_facts accounts pf hnd hPol hi room cert capital lockedMm hMP hLe hVM run).2
    j hj (preAccount ▸ live.1) (preAccount ▸ live.2.1)
  obtain ⟨a', lookup, -, data⟩ := (TypedVaultWire.commit_slot_unchanged_of_mem b (hnd j) fun x hx =>
    (tailKeep x (TypedVaultWire.span_owner_or_data_sub_slot b (hnd j) hx)).trans (keep x hx)).1 a old
  exact ⟨a', lookup, data⟩

private theorem raw_effect {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : MathSpecs.StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) : FinancialEffect s t d m := by
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect pf hi room run
  apply FinancialEffect.of_fields
  rw [c.rm]
  exact MarketInsBufEq.refl _

private theorem close_effect {d m p : Ptr} (pf : PFrame d m p) (long : Bool) (raw : UInt64)
    {s t : SvmState} (room : MathSpecs.StackRoom s 16)
    (run : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw true
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw true)
      s = .ok () t) : FinancialEffect s t d m :=
  FinancialEffect.of_fields (closeSide_insBufEq pf long raw true room run)

private theorem free_effect {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (run : freeLegIfEmpty p i s = .ok () t) : FinancialEffect s t d m :=
  FinancialEffect.of_mkt_eq (TypedTradeWire3.freeLegIfEmpty_pres pf hi run).2.1
theorem adl_step {a b r : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 8)
    (h : deriveAdlU64 a b s = .ok r t) : MathSpecs.StackStep s t 8 ∧ MemStackOr s t (fun _ => False) :=
  ⟨(deriveAdlU64_spec room h).2.2.1, (deriveAdlU64_spec room h).2.2.2.1⟩
theorem prop_step {a b c r : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 8)
    (h : proportionalOiForRawU64 a b c s = .ok r t) : MathSpecs.StackStep s t 8 ∧ MemStackOr s t (fun _ => False) :=
  ⟨(proportionalOiForRawU64_spec room h).2.1, (proportionalOiForRawU64_spec room h).2.2.1⟩
private theorem adl_effect {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw : UInt64) (room : MathSpecs.StackRoom s 48)
    (active : (Market.read s m).status = STATUS_ACTIVE)
    (h : adlActive m side raw s = .ok () t) : FinancialEffect s t d m := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold adlActive at h
  svm_symexec h using [prop_step, adl_step]
  have c := ((c.stackOnly f hproportionalOiForRawU64_1).stackOnly f hderiveAdlU64_1).stackOnly f hderiveAdlU64_1_1
  have sr : MathSpecs.StackRoom _ 16 := hstack.room_after (room.mono (by omega))
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · setM Market.read_after_set_status
    have next := close_effect pf (side == SIDE_LONG) raw (sr.of_sp_eq (storeU8_sp hk)) h
    refine FinancialEffect.trans ?_ next
    change SettleEffect _ _
    rw [c.rm]
    exact (TypedCoreInsBufLink.effect_flip) _ active
  · obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    have hr := hstack.room_after (need := 16) (room.mono (by omega))
    svm_symexec h using [adl_step]
    have vm := pf.vm
    apply FinancialEffect.of_fields
    rw [show Market.read t m = _ from by svm_struct_update]
    exact MarketInsBufEq.refl _
theorem mode0_effect {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw cur : UInt64) (room : MathSpecs.StackRoom s 128)
    (live : (Market.read s m).status = STATUS_ACTIVE ∨ (Market.read s m).status = STATUS_WINDDOWN)
    (h : mode0Phase m p i side raw cur s = .ok () t) : FinancialEffect s t d m := by
  replace h := SvmPeel.bind_loadU8_ok h
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  obtain ⟨_, u, close, h⟩ := (bind_ok_iff ..).mp h
  have balance : FinancialEffect s u d m := by
    split at close
    · exact close_effect pf (side == SIDE_LONG) raw (room.mono (by omega)) close
    · have active : (Market.read s m).status = STATUS_ACTIVE := live.resolve_right (by
        intro eq
        simp only [Market.read] at eq
        simp only [eq, beq_self_eq_true] at *
        contradiction)
      exact adl_effect pf hi side raw (room.mono (by omega)) active close
  have step : MathSpecs.StackStep s u 64 := (IdK.run (hr := fun _ => room.mono (by omega)) (hok := close) (by
    have c := cl3 false d m
    apply IdK.mono
    unfold adlActive proportionalOiForRawU64 deriveAdlU64
    ikunf
    repeat' first | exact close_idk3_long pf _ _ | exact close_idk3_short pf _ _ | ik3s | omega)).1
  bdn ret v debit
  exact balance.trans ((raw_effect (side := none) pf hi (step.room_after (room.mono (by omega))) debit).trans
    (free_effect pf hi h))
theorem mode1_effect {dex mkt victim takeover : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 456)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t) :
    FinancialEffect s t dex.dataPtr mkt.dataPtr := by
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok h).2
  obtain ⟨hj, _, dx4, mk4, _⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 find
  obtain ⟨_, active, _, _, _, _, sp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ find
  have room4 := room.of_sp_eq sp4
  obtain ⟨_, s6, settle, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (SvmPeel.bind_loadU8_ok h)).2
  have b6 := (show FinancialEffect s4 s6 dex.dataPtr mkt.dataPtr from
    settle_effect tf.pf hj cur false rfl rfl rfl rfl (room4.mono (by omega)) settle)
  obtain ⟨_, step6, _⟩ := o13_settle_cert tf.pf hj (room4.mono (by omega)) active settle
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, raw7, h⟩ := (bind_ok_iff ..).mp h
  have b7 := raw_effect (side := some side) tf.pf hj (room6.mono (by omega)) raw7
  obtain ⟨_, _, _, _, _, _, step7, _⟩ := TypedTradeWire3.creditLegRaw_pres tf.pf hj side raw cur
    ((settleAndRefreshLeg_id tf.pf hj (room4.mono (by omega)) settle).2 ▸ active)
    (room6.mono (by omega)) raw7
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  obtain ⟨_, v, debit, free⟩ := (bind_ok_iff ..).mp h
  exact (FinancialEffect.of_reads dx4 mk4).trans (b6.trans (b7.trans ((financial_stack pf mem8).trans
    ((raw_effect (side := none) pf hi (step8.room_after (room7.mono (by omega))) debit).trans
      (free_effect pf hi free)))))

theorem liquidate_active {input : Ptr} {s post : SvmState}
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
      .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s)
    (run : handleLiquidate input s = .ok () post) :
    (Market.read s mkt.dataPtr).status = STATUS_ACTIVE := by
  unfold handleLiquidate at run
  obtain ⟨accs, middle, parsed, h⟩ := (bind_ok_iff ..).mp run
  rw [unpack] at parsed
  cases parsed
  dsimp only at h
  obtain ⟨n, -, h⟩ := bind_pureM_ok (PureM.numAccounts _) h
  obtain ⟨mode, -, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨qty, -, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨⟨⟩, -, h⟩ := bind_pureM_ok (checkDMP_pure dex mkt victim pid) h
  iterate 2 obtain ⟨⟨⟩, linked, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  obtain ⟨⟨⟩, -, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨⟨⟩, -, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  obtain ⟨active, -⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU8_ok h)
  exact eq_of_beq active

private theorem liquidation_effect (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, -, -, hi, -, -, -, input, loc, settle, refresh, steps, -,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, -, feeRun, tail⟩ := parsed
  have active0 := liquidate_active unpack run
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have roomIn : MathSpecs.StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, -, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := by
    change (Leg.read feeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).active ≠ 0
    rw [legs i hi]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : MathSpecs.StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have feeEq := fee_market_eq P pf hnd policy hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have settlement : FinancialEffect sIn sSettle (b.dataPtr 0) (b.dataPtr 1) :=
    settle_effect pf hi cur (mode == 0) rfl rfl rfl rfl roomIn settle
  have balance := ((financial_stack pf input.1).trans settlement).trans
    ((financial_stack pf mem).trans (FinancialEffect.of_mkt_eq feeEq))
  have fsClean (j : Fin 7) (hj : j = 0 ∨ j = 1) {x : Ptr} (hx : inSpanNat (b.slotPtr j.val) 88 x) :
      feeOut.mem x = b.sPre.mem x :=
    mem_clean FS.foot (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j))
      (fun hit => by
        rcases FS.hdsS j.val hit with h | h
        all_goals rcases hj with rfl | rfl
        all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx
  have finish (ex : List Nat) (exSlots : ∀ j ∈ ex, j = 7)
      (tailMem : MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ ex)))
      (effect : FinancialEffect feeOut post (b.dataPtr 0) (b.dataPtr 1)) :
      ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
        InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 := by
    have hdr : AccMemUnchanged b.sPre post (b.slotPtr 1) 88 := fun x hx =>
      ((mem_clean (ds1 := []) (tailMem.weaken fun _ => Or.inl ∘ Or.inl)
        (Nat.lt_of_lt_of_le (by decide : 1 < 7) b.hLen) (b.hNonDup 1 (hnd 1)) nofun (Or.inr rfl)
        (Nat.le_add_right _ _) hx).trans (fsClean 1 (Or.inr rfl) hx)).symm
    have rb := (TxCommitFrame.readback_of_header (b := b) ⟨hnd 1, P.wM⟩ hdr).1
    have total : SettleEffect (Market.read b.sPre (b.dataPtr 1)) (Market.read post (b.dataPtr 1)) :=
      dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1) ▸ balance.trans effect
    obtain ⟨ins, buf⟩ := effect_shapes total P.rdM (rb.readStruct (svm_codec Market) (size_le P.hM P.szM))
    exact ⟨b.key 1, P.oM, _, P.hM, rb.lookup, ins, buf⟩
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, -, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) (fun _ hx => (fsClean 0 (Or.inl rfl) hx).symm)).1 num nine pf
      (size_le P.hD P.szD) (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    obtain ⟨oQ, oldQ, typedQ, -, -⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, -⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (hit : TypedKernelInvPfl.PflFoot
        (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    have tailMem : MemStackOr feeOut post (DirtyData b ([0, 1, 2] ++ [7])) :=
      out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
        h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
    exact finish [7] (fun _ => List.mem_singleton.mp) tailMem (mode1_effect pf hi ts.frame FS.room rest)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    obtain ⟨ident, -, frame, -, -⟩ := mode0_id_frame_gsum pf hi side _ cur
      (FS.room.mono (by omega)) tail
    have live : (Market.read feeOut (b.dataPtr 1)).status = STATUS_ACTIVE ∨
        (Market.read feeOut (b.dataPtr 1)).status = STATUS_WINDDOWN := by
      obtain ⟨⟨R, A, -, -, status, -⟩, -⟩ := balance
      exact status.elim (fun same => Or.inl (same.trans active0)) (fun flip => Or.inr flip.2)
    exact finish [] nofun (frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit))
      (mode0_effect pf hi side _ cur (FS.room.mono (by omega)) live tail)

end FinancialLiquidation

open TypedTradeWire3

/-- A compiled bilateral trade composes settlement and the field-preserving matching stages. -/
theorem compiled_trade_ins_buf_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleTrade ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .trade sg m1 m2 ∧ CoreBufLiveOpRecord .trade sg m1 m2 ∧
      MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨len, k, dex, market, left, right, body⟩ := TypedTradeWire3.handleTrade_core_spec w bounds run
  let b := fullBundle bounds w.progId
  have quad := FinancialTrade.owned_quad dex market left right
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨effect, -⟩ := FinancialTrade.trade_md w bounds run quad
  have memory : MemStackOr b.sPre post (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (TypedTradeWire3.dataSlots_wall dex market left right)
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx b rfl memory
    market.nd market.old market.fits market.wr
  have eff : SettleEffect (Market.read b.sPre (b.dataPtr 1)) (Market.read post (b.dataPtr 1)) :=
    dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1) ▸ effect
  obtain ⟨ins, buf⟩ := effect_shapes eff
    (TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits).symm read
  exact ⟨b.key ⟨1, by omega⟩, b.acct ⟨1, by omega⟩, m2, market.old, hm2, settle_laws_of_shapes ins buf⟩

/-- Every compiled matcher market derives its financial records from its settlement execution. -/
theorem compiled_tradeWithMatcher_ins_buf_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave w.progId hCpi)
    (run : Core.TradeAndLiqOps.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (k : Nat) (len : 6 + k ≤ metas.length),
      k = ((serializeTxWithCpi c metas sg ix w.progId hCpi).readU8
        (afterAccsPtr ACC_MEM_LO (TypedTradeWire3.fullBundle bounds w.progId).specs + 8 + 1)).toNat ∧
      0 < k ∧ k ≤ 8 ∧
      ∀ (j : Nat) (hj : j < k), ∃ m1 m2 : ChainAcct,
        c.accts ((fullBundle bounds w.progId).key ⟨6 + j, by omega⟩) = some m1 ∧
        (commitTx c metas sg post).accts
          ((fullBundle bounds w.progId).key ⟨6 + j, by omega⟩) = some m2 ∧
        CoreLiveOpRecord .tradeWithMatcher sg m1 m2 ∧ CoreBufLiveOpRecord .tradeWithMatcher sg m1 m2 ∧
        MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧
        (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨k, len, byteCount, positive, bound, markets⟩ := FinancialTrade.matcher_effect w bounds policy run
  refine ⟨k, len, byteCount, positive, bound, fun j hj => ?_⟩
  obtain ⟨m1, m2, old, new, ins, buf⟩ := markets j hj
  exact ⟨m1, m2, old, new, settle_laws_of_shapes ins buf⟩

/-- Compiled liquidation derives both financial records, including takeover settlement and ADL wind-down. -/
theorem compiled_liquidate_ins_buf_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .liquidate sg m1 m2 ∧ CoreBufLiveOpRecord .liquidate sg m1 m2 ∧
      MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨key, m1, m2, old, new, ins, buf⟩ :=
    FinancialLiquidation.liquidation_effect w bounds inv policy h22 signer scope run
  exact ⟨key, m1, m2, old, new, settle_laws_of_shapes ins buf⟩

/-- Financial discharge and exact combined steps, with the Core records derived internally. -/
theorem compiled_core_liveOps_discharge_ins_buf_laws (w : TypedWorld)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} {trackedKey : Pubkey} {tracked1 tracked2 : ChainAcct}
    (op : LiveOp) (bounds : AgaveTxBounds c metas sg ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.VaultSeedScope op metas)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post)
    (oldTracked : c.accts trackedKey = some tracked1)
    (newTracked : (commitTx c metas sg post).accts trackedKey = some tracked2)
    (liveTracked1 : isLiveMktAcct w.progId tracked1) (liveTracked2 : isLiveMktAcct w.progId tracked2)
    (zero : ∀ key m, c.accts key = some m → ResolvedFrontedZero m) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧ ResolvedFrontedZero m2 ∧
      (op ≠ .withdrawInsurance → ∀ poolKey : Pubkey,
        CoreBufExecution op m1 m2 → isLiveMktAcct w.progId m1 → isLiveMktAcct w.progId m2 →
        acctMktInsuranceAuth m1 = poolKey → poolKey ≠ Pubkey.zero → poolKey ∉ sg →
        CombinedInsStep w.progId poolKey (acctMktMaxFrontBps m1).toNat
          ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, 0,
            decide (acctMktStatus m1 = STATUS_RESOLVED))
          ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, 0,
            decide (acctMktStatus m2 = STATUS_RESOLVED)) ∧
        ∃ a b, CombinedBufStep w.progId poolKey a b ∧ BufferTrace a b ∧
          a.cash = (acctMktBuffer m1).toNat ∧ b.cash = (acctMktBuffer m2).toNat) := by
  let G (o : LiveOp) : Prop :=
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      (o ≠ .withdrawInsurance → CoreLiveOpRecord o sg m1 m2 ∧ CoreBufLiveOpRecord o sg m1 m2) ∧
      MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧ ResolvedFrontedZero m2
  suffices h : G op by
    obtain ⟨key, m1, m2, old, new, recs, ins, buf, rz⟩ := h
    exact ⟨key, m1, m2, old, new, ins, buf, rz, fun hne poolKey exec l1 l2 au nz us =>
      (compiled_core_dispatch_ins_buf_laws op exec (recs hne).1 (recs hne).2 l1 l2 au nz us).2.2⟩
  have finishFrame {o : LiveOp}
      (hScope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
        .depositCollateral, .withdrawCollateral, .claimReward, .closeAccount, .setPortfolioMatcher])
      (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) : G o := by
    have fields := compiled_frame_liveOps_ins_buf_fields o hScope bounds policy h22 w.hProgNe2022 hRun
      oldTracked newTracked liveTracked1 liveTracked2
    obtain ⟨insRecord, bufRecord⟩ := frame_records (sg := sg) o hScope fields
    obtain ⟨ins, buf, preserved⟩ := ins_buf_laws_of_fields_eq (perc := w.progId) (sg := sg)
      fields (zero trackedKey tracked1 oldTracked)
    exact ⟨trackedKey, tracked1, tracked2, oldTracked, newTracked, fun _ => ⟨insRecord, bufRecord⟩, ins, buf, preserved⟩
  have finishEx {o : LiveOp}
      (h : ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
        CoreLiveOpRecord o sg m1 m2 ∧ CoreBufLiveOpRecord o sg m1 m2 ∧
        MktInsStepLaw w.progId sg m1 m2 ∧ MktBufStepLaw w.progId sg m1 m2 ∧
        (ResolvedFrontedZero m1 → ResolvedFrontedZero m2)) : G o := by
    obtain ⟨key, m1, m2, old, new, insRecord, bufRecord, ins, buf, preserve⟩ := h
    exact ⟨key, m1, m2, old, new, fun _ => ⟨insRecord, bufRecord⟩, ins, buf, preserve (zero key m1 old)⟩
  cases op with
  | initDex | createMarket | updateOracle | initPortfolio | depositCollateral | withdrawCollateral
  | claimReward | closeAccount | setPortfolioMatcher => exact finishFrame (by simp) run
  | depositInsurance => exact finishEx (compiled_depositInsurance_ins_buf_laws bounds policy w.hProgNe2022 run)
  | withdrawBuffer => exact finishEx (compiled_withdrawBuffer_ins_buf_laws bounds policy w.hProgNe2022 run)
  | depositBuffer => exact finishEx (compiled_depositBuffer_ins_buf_laws bounds policy w.hProgNe2022 run)
  | startWindDown => exact finishEx (compiled_startWindDown_ins_buf_laws bounds run)
  | refreshLeg => exact finishEx (compiled_refreshLeg_ins_buf_laws bounds run)
  | clearDeadLeg => exact finishEx (compiled_clearDeadLeg_ins_buf_laws w bounds run)
  | trade => exact finishEx (compiled_trade_ins_buf_laws w bounds run)
  | liquidate => exact finishEx (compiled_liquidate_ins_buf_laws w bounds inv policy h22 signer scope run)
  | withdrawInsurance =>
    obtain ⟨key, m1, m2, old, new, -, -, -, -, -, ins, buf, preserve⟩ :=
      compiled_withdrawInsurance_ins_buf_laws bounds policy w.hProgNe2022 run
    exact ⟨key, m1, m2, old, new, fun h => (h rfl).elim, ins, buf, preserve (zero key m1 old)⟩
  | resolveMarket =>
    obtain ⟨key, m1, m2, old, new, insRecord, bufRecord, ins, buf, resolved⟩ :=
      compiled_resolveMarket_ins_buf_laws bounds run
    exact ⟨key, m1, m2, old, new, fun _ => ⟨insRecord, bufRecord⟩, ins, buf, resolved⟩
  | claimResolved =>
    obtain ⟨key, m1, m2, old, new, discharge⟩ := compiled_claimResolved_ins_buf_laws w bounds run
    obtain ⟨insRecord, bufRecord, ins, buf, resolved⟩ := discharge (zero key m1 old)
    exact ⟨key, m1, m2, old, new, fun _ => ⟨insRecord, bufRecord⟩, ins, buf, resolved⟩
  | tradeWithMatcher =>
    obtain ⟨k, len, byteCount, positive, bound, markets⟩ :=
      compiled_tradeWithMatcher_ins_buf_laws w bounds policy run
    obtain ⟨m1, m2, old, new, insRecord, bufRecord, ins, buf, preserve⟩ := markets 0 positive
    exact ⟨_, m1, m2, old, new, fun _ => ⟨insRecord, bufRecord⟩, ins, buf, preserve (zero _ m1 old)⟩

end Percolator.Verify.TypedCoreLiveOpsDischarge

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreLiveOpsDischarge."
