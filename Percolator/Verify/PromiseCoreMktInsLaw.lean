/-
  Percolator.Verify.PromiseCoreMktInsLaw — `MktInsStepLaw` and `MktBufStepLaw` from compiled `Core.dispatch`
  across all 21 live Core opcodes (#206 row E, #200 G5, #220), discharging both hypotheses in
  `ins_lp_share_conservation_unconditional_core` and non-bad-debt buffer LP share conservation
  (`buf_lp_share_conservation_noBadDebt_core`, deriving `w.Inv` along Core segments from `w.Inv c0`).
-/
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.PromiseInsuranceLp
set_option autoImplicit false
namespace Percolator.Verify.PromiseCoreMktInsLaw
open LeanSVM LeanSVM.Verify Percolator.Core.VaultOps Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.PromiseCoreWaveHandlers Percolator.Verify.PromiseCoreWaveHandlersSimple
open Percolator.Verify.PromiseCoreWaveHandlersTrade Percolator.Verify.PromiseCoreWaveHandlersTradeCore
open Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher Percolator.Verify.PromiseCoreWaveHandlersLiq
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Verify.PromiseInsuranceTxSpecs Percolator.InsuranceModule
open Percolator.Verify.TypedModuleMathAndIns (InsLiquidityAccounts)
open Percolator.Verify.PromiseLpExitGame (ratio_trans)
open Percolator.Core.Kernels.Specs (InsRel BufRel)

/-! ### Record-level shapes of the law -/
section Law
variable {pid : Pubkey} {sg : List Pubkey} {a a' : ChainAcct}
/-- `InsRel` on the typed records of two accounts is `MktInsStepLaw`. -/
theorem law_of_insRel (h : InsRel (mktOf a) (mktOf a')) : MktInsStepLaw pid sg a a' := fun _ _ =>
  ⟨h.st.mpr, fun r f => (h.res (h.st.mp r)).1 (f.resolve_left (not_not_intro (h.st.mp r))),
    .inr ⟨fun n => let ⟨sum, mv⟩ := h.live (mt h.st.mpr n)
      ⟨Nat.le_of_eq sum.symm, mv.imp_right fun cap => ⟨sum, cap⟩⟩, fun r => (h.res (h.st.mp r)).2⟩⟩
/-- `ResolveRel` (`InsRel`, or the market ends `RESOLVED` with `insFronted = 0`) is `MktInsStepLaw`. -/
theorem law_of_resolveRel (h : ResolveRel (mktOf a) (mktOf a')) : MktInsStepLaw pid sg a a' :=
  h.elim law_of_insRel fun ⟨hSw, hIns⟩ _ _ =>
    ⟨fun _ => hSw.2.1, fun _ hP => hSw.2.2.1 hP, .inr ⟨fun n => absurd hSw.2.1 n, fun _ => hIns⟩⟩
/-- A typed update `M` of the record of `a` that keeps the five insurance-ledger fields. -/
theorem law_kept {M : Market} (hr : mktOf a' = M)
    (h : (M.status, M.insurance, M.insFronted, M.maxFrontBps, M.insuranceAuth) = ((mktOf a).status,
      (mktOf a).insurance, (mktOf a).insFronted, (mktOf a).maxFrontBps, (mktOf a).insuranceAuth)) :
    MktInsStepLaw pid sg a a' := law_of_insRel (.ofEq (hr ▸ h))
/-- `DepositInsurance`: `insurance` rises by `amt` without wrapping, every other ledger field is kept. -/
theorem law_deposit {amt : UInt64} (hr : mktOf a' = { mktOf a with insurance := (mktOf a).insurance + amt })
    (nw : (mktOf a).insurance.toNat + amt.toNat < 2 ^ 64) : MktInsStepLaw pid sg a a' := fun _ _ => by
  have s : (mktOf a').status = (mktOf a).status := by rw [hr]
  have f : (mktOf a').insFronted.toNat = (mktOf a).insFronted.toNat := by rw [hr]
  have i : (mktOf a).insurance.toNat ≤ (mktOf a').insurance.toNat :=
    hr ▸ (MathAuto.toNat_add_eq nw).symm ▸ Nat.le_add_right _ _
  exact ⟨fun r => s.trans r, fun r h => f.trans (h.resolve_left (not_not_intro (s.symm.trans r))),
    .inr ⟨fun _ => ⟨Nat.add_le_add i (Nat.le_of_eq f.symm), .inl ⟨i, Nat.le_of_eq f⟩⟩, fun _ _ => i⟩⟩
/-- `WithdrawInsurance`: `insurance` falls by `amt ≤ insurance`, and the nonzero `insuranceAuth` signs. -/
theorem law_withdraw {amt : UInt64} (hr : mktOf a' = { mktOf a with insurance := (mktOf a).insurance - amt })
    (le : amt ≤ (mktOf a).insurance) (nz : (mktOf a).insuranceAuth ≠ Pubkey.zero)
    (sig : (mktOf a).insuranceAuth ∈ sg) : MktInsStepLaw pid sg a a' := fun _ _ => by
  have s : (mktOf a').status = (mktOf a).status := by rw [hr]
  have f : (mktOf a').insFronted.toNat = (mktOf a).insFronted.toNat := by rw [hr]
  have i : (mktOf a').insurance.toNat ≤ (mktOf a).insurance.toNat :=
    hr ▸ (MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp le)).symm ▸ Nat.sub_le _ _
  exact ⟨fun r => s.trans r, fun r h => f.trans (h.resolve_left (not_not_intro (s.symm.trans r))),
    .inl ⟨nz, sig, f, i⟩⟩
private theorem stepLaws_of_opRel {o : LiveOp} (hr : opRel o (mktOf a) (mktOf a'))
    (hb : BufRel (mktOf a) (mktOf a')) : MktInsStepLaw pid sg a a' ∧ MktBufStepLaw pid sg a a' := by
  have ib (hi : InsRel (mktOf a) (mktOf a')) : MktBufStepLaw pid sg a a' := fun _ _ => by
    by_cases h2 : (mktOf a').status = STATUS_RESOLVED
    · rcases hb.res h2 with ⟨eS, eB, eF, eC⟩ | ⟨hW, hR, hF0, hBL, hRt⟩
      · have h1 : (mktOf a).status = STATUS_RESOLVED := hi.st.mp h2
        exact ⟨hb.st, fun _ hP => (hi.res h1).1 (hP.resolve_left (not_not_intro h1)),
          .inr (.inl ⟨Nat.le_of_eq (congrArg UInt64.toNat eB.symm), eF, eS, eC⟩)⟩
      · exact ⟨fun _ => hR, fun _ => hF0, .inr (.inr (.inr ⟨hW, hR, hF0, hBL, hRt⟩))⟩
    · obtain ⟨hBL, hCEq⟩ := hb.live h2
      have hMono : BufStatusMono a a' := by
        rcases hb.mono with m | ⟨_, hR⟩
        · exact m
        · exact absurd hR h2
      have hSum := (hi.live (mt hi.st.mpr h2)).1
      exact ⟨hb.st, fun h => absurd h h2,
        .inr (.inr (.inl ⟨hBL, h2, hCEq, Nat.le_of_eq hSum.symm, hMono⟩))⟩
  cases o
  case resolveMarket =>
    exact ⟨law_of_resolveRel hr, hr.elim ib fun ⟨hSw, _⟩ _ _ =>
      ⟨fun _ => hSw.2.1, fun _ hP => hSw.2.2.1 hP, .inr (.inr (.inr hSw))⟩⟩
  case claimResolved => exact ⟨law_of_insRel hr.1, ib hr.1⟩
  all_goals exact ⟨law_of_insRel hr, ib hr⟩
/-- A typed update `M` of the record of `a` that keeps the five buffer-ledger fields. -/
theorem bufLaw_kept {M : Market} (hr : mktOf a' = M)
    (h : (M.status, M.bufferAuth, M.buffer, M.cumBadDebtPaid, M.insFronted) = ((mktOf a).status,
      (mktOf a).bufferAuth, (mktOf a).buffer, (mktOf a).cumBadDebtPaid, (mktOf a).insFronted)) :
    MktBufStepLaw pid sg a a' := fun _ _ => by
  have hP := hr ▸ h
  simp only [Prod.mk.injEq] at hP
  obtain ⟨e1, e2, e3, e4, e5⟩ := hP
  exact ⟨fun r => e1.trans r,
    fun r hP => (congrArg UInt64.toNat e5).trans (hP.resolve_left (not_not_intro (e1.symm.trans r))),
    .inr (.inl ⟨Nat.le_of_eq (congrArg UInt64.toNat e3.symm), Nat.le_of_eq (congrArg UInt64.toNat e5), e1, e4⟩)⟩
/-- `DepositBuffer`: `buffer` rises by `amt` without wrapping, every other ledger field is kept. -/
theorem bufLaw_deposit {amt : UInt64} (hr : mktOf a' = { mktOf a with buffer := (mktOf a).buffer + amt })
    (nw : (mktOf a).buffer.toNat + amt.toNat < 2 ^ 64) : MktBufStepLaw pid sg a a' := fun _ _ => by
  have hs : (mktOf a').status = (mktOf a).status := by rw [hr]
  have hf : (mktOf a').insFronted.toNat = (mktOf a).insFronted.toNat := by rw [hr]
  have hd : (mktOf a').cumBadDebtPaid = (mktOf a).cumBadDebtPaid := by rw [hr]
  have bLe : (mktOf a).buffer.toNat ≤ (mktOf a').buffer.toNat :=
    hr ▸ (MathAuto.toNat_add_eq nw).symm ▸ Nat.le_add_right _ _
  exact ⟨fun r => hs.trans r, fun r h => hf.trans (h.resolve_left (not_not_intro (hs.symm.trans r))),
    .inr (.inl ⟨bLe, Nat.le_of_eq hf, hs, hd⟩)⟩
/-- `WithdrawBuffer`: `buffer` falls by `amt ≤ buffer`, nonzero `bufferAuth` signs, insurance/fronted kept. -/
theorem bufLaw_withdraw {amt : UInt64} (hr : mktOf a' = { mktOf a with buffer := (mktOf a).buffer - amt })
    (le : amt ≤ (mktOf a).buffer) (nz : (mktOf a).bufferAuth ≠ Pubkey.zero) (sig : (mktOf a).bufferAuth ∈ sg) :
    MktBufStepLaw pid sg a a' := fun _ _ => by
  have hs : (mktOf a').status = (mktOf a).status := by rw [hr]
  have hi : (mktOf a').insurance.toNat = (mktOf a).insurance.toNat := by rw [hr]
  have hf : (mktOf a').insFronted.toNat = (mktOf a).insFronted.toNat := by rw [hr]
  have hd : (mktOf a').cumBadDebtPaid = (mktOf a).cumBadDebtPaid := by rw [hr]
  have bLe : (mktOf a').buffer.toNat ≤ (mktOf a).buffer.toNat :=
    hr ▸ (MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp le)).symm ▸ Nat.sub_le _ _
  exact ⟨fun r => hs.trans r, fun r h => hf.trans (h.resolve_left (not_not_intro (hs.symm.trans r))),
    .inl ⟨nz, sig, bLe, hd, hi, hf⟩⟩
end Law

/-! ### One law statement over `LiveOp` -/
section Ops
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {sPost : SvmState} {k : Pubkey} {a a' : ChainAcct}
private theorem postGen_one {Law : ChainAcct → ChainAcct → Prop} (hEq : ∀ a b, mktOf b = mktOf a → Law a b)
    {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas signers ix w.progId 7}
    {sz : UInt64} {magic : UInt32} {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (pre : PreGen codec b sz magic) (pg : PostGen codec b src dst mint amount du au hCpi sPost)
    (hSt : ∀ a', isLiveMktAcct w.progId (b.acct 1) → codec.readBytes a'.data = au (codec.readBytes (b.acct 1).data) →
      Law (b.acct 1) a')
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a')
    (l : isLiveMktAcct w.progId a) : Law a a' := by
  obtain ⟨a2, h2, -, -, h⟩ := postGen_markets w.hProgNe2022 pre pg ha l
  cases Option.some.inj (h2.symm.trans ha')
  rcases h with hd | ⟨rfl, hr⟩
  · exact hEq a a' (by rw [mktOf, mktOf, hd])
  · exact hSt _ l hr
private theorem postGen_laws {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas signers ix w.progId 7}
    {sz : UInt64} {magic : UInt32} {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (pre : PreGen codec b sz magic) (pg : PostGen codec b src dst mint amount du au hCpi sPost)
    (hSt : ∀ a', isLiveMktAcct w.progId (b.acct 1) → codec.readBytes a'.data = au (codec.readBytes (b.acct 1).data) →
      MktInsStepLaw w.progId signers (b.acct 1) a' ∧ MktBufStepLaw w.progId signers (b.acct 1) a')
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a') :
    MktInsStepLaw w.progId signers a a' ∧ MktBufStepLaw w.progId signers a a' :=
  ⟨fun l l' => postGen_one (Law := MktInsStepLaw w.progId signers)
      (fun _ _ e => law_of_insRel (.ofEq (e ▸ rfl))) pre pg (fun _ l1 hr => (hSt _ l1 hr).1) ha ha' l l l',
   fun l l' => postGen_one (Law := MktBufStepLaw w.progId signers)
      (fun _ _ e => bufLaw_kept e rfl) pre pg (fun _ l1 hr => (hSt _ l1 hr).2) ha ha' l l l'⟩
/-- Read both market laws from the same pair of committed accounts. -/
theorem market_post (w : TypedWorld) (o : LiveOp) :
    HandlerPost w o fun _ sg _ c t => ∀ k a a', c.accts k = some a → t.accts k = some a' →
      MktInsStepLaw w.progId sg a a' ∧ MktBufStepLaw w.progId sg a a' := by
  intro c metas signers ix hCpi sPost hB hInv hPol h22 hSig run hScope k a a' ha ha'
  have ne := w.hProgNe2022
  have pfl {b : TxSlotBundle c metas signers ix w.progId 7}
      (pre : PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO) {a' : ChainAcct}
      (m : isLiveMktAcct w.progId (b.acct 1)) :
      MktInsStepLaw w.progId signers (b.acct 1) a' ∧ MktBufStepLaw w.progId signers (b.acct 1) a' :=
    absurd (pre.stSize.symm.trans m.2.1) (by decide)
  by_cases ho : o.code ∈ tokenOpCodes
  · cases o
    case depositCollateral =>
      obtain ⟨b, -, -, -, -, pre, pg, -⟩ := handleDepositCollateral_complete hB hPol ne hScope.funds run
      exact postGen_laws pre pg.1 (fun _ m _ => pfl pre m) ha ha'
    case withdrawCollateral =>
      obtain ⟨b, -, -, -, -, -, pre, pg, -⟩ := handleWithdrawCollateral_complete hB hPol ne hScope.funds .empty run
      exact postGen_laws pre pg.1 (fun _ m _ => pfl pre m) ha ha'
    case depositInsurance =>
      obtain ⟨b, -, -, -, -, -, pre, pg, nw, -⟩ := handleDepositInsurance_gen_noWrap hB hPol ne hScope.funds run
      exact postGen_laws pre pg (fun _ _ hr => ⟨law_deposit hr nw, bufLaw_kept hr rfl⟩) ha ha'
    case withdrawInsurance =>
      obtain ⟨b, auth, -, nz, key, -, le, -, -, pre, pg⟩ := handleWithdrawInsurance_gen hB hPol ne hScope.funds run
      have rd : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := pre.stRead
      rw [← rd] at nz key le
      exact postGen_laws pre pg (fun _ _ hr => ⟨law_withdraw hr le nz (key ▸ auth.signer), bufLaw_kept hr rfl⟩) ha ha'
    case claimReward =>
      obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleClaimReward_complete hB hPol ne hScope.funds run
      exact postGen_laws pre pg.1 (fun _ _ hr => ⟨law_kept hr rfl, bufLaw_kept hr rfl⟩) ha ha'
    case depositBuffer =>
      obtain ⟨b, -, -, -, -, -, pre, pg, nw, -⟩ := handleDepositBuffer_gen_noWrap hB hPol ne hScope.funds run
      exact postGen_laws pre pg (fun _ _ hr => ⟨law_kept hr rfl, bufLaw_deposit hr nw⟩) ha ha'
    case withdrawBuffer =>
      obtain ⟨b, auth, -, nz, key, -, le, -, -, pre, pg⟩ := handleWithdrawBuffer_gen hB hPol ne hScope.funds run
      have rd : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := pre.stRead
      rw [← rd] at nz key le
      exact postGen_laws pre pg (fun _ _ hr => ⟨law_kept hr rfl, bufLaw_withdraw hr le nz (key ▸ auth.signer)⟩) ha ha'
    all_goals exact absurd ho (by decide)
  · have hNon := nonVault_handlerBoth w o ho c metas signers ix hCpi sPost hB hInv hPol h22 hSig run hScope
    exact ⟨fun l l' => (stepLaws_of_opRel (hNon.2.1 k a a' ha ha' l l') (hNon.2.2.1 k a a' ha ha' l l')).1 l l',
      fun l l' => (stepLaws_of_opRel (hNon.2.1 k a a' ha ha' l l') (hNon.2.2.1 k a a' ha ha' l l')).2 l l'⟩

variable (c metas signers ix hCpi sPost k a a') in
/-- Specialize a transaction postcondition to a single pre/post account lookup. -/
abbrev MarketLaw (w : TypedWorld) (handler : SvmProgram) (scope result : Prop) : Prop :=
  AgaveTxBounds c metas signers ix → w.Inv c → CpiPolicyAgave w.progId hCpi →
  Token2022NoOwnerEscalation w.progId hCpi →
  ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers → scope →
  handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
  c.accts k = some a → (commitTx c metas signers sPost).accts k = some a' → result

local notation "forOp" W:max O:max R:max => MarketLaw c metas signers ix hCpi sPost k a a' W
  (LiveOp.handler O) (TypedWorld.StepScope W O c metas) R
local notation "forDispatch" W:max R:max => MarketLaw c metas signers ix hCpi sPost k a a' W
  Core.dispatch (TypedWorld.TxVaultScope W c metas signers ix hCpi) R

theorem core_op_mktStepLaws (w : TypedWorld) (o : LiveOp) :
    forOp w o (MktInsStepLaw w.progId signers a a' ∧ MktBufStepLaw w.progId signers a a') :=
  fun b inv pol guard sig scope run => market_post w o c metas signers ix hCpi sPost
    b inv pol guard sig run scope k a a'

theorem core_dispatch_mktStepLaws (w : TypedWorld) :
    forDispatch w (MktInsStepLaw w.progId signers a a' ∧ MktBufStepLaw w.progId signers a a') := by
  intro b inv pol guard sig scope run
  obtain ⟨o, code, handler⟩ := routeOK b run
  exact core_op_mktStepLaws w o b inv pol guard sig (scope o sPost code run) handler

theorem core_op_mktInsStepLaw (w : TypedWorld) (o : LiveOp) : forOp w o (MktInsStepLaw w.progId signers a a') :=
  fun b i p e g h r x y => (core_op_mktStepLaws w o b i p e g h r x y).1

theorem core_op_mktBufStepLaw (w : TypedWorld) (o : LiveOp) : forOp w o (MktBufStepLaw w.progId signers a a') :=
  fun b i p e g h r x y => (core_op_mktStepLaws w o b i p e g h r x y).2

theorem core_dispatch_mktInsStepLaw (w : TypedWorld) : forDispatch w (MktInsStepLaw w.progId signers a a') :=
  fun b i p e g h r x y => (core_dispatch_mktStepLaws w b i p e g h r x y).1

theorem core_dispatch_mktBufStepLaw (w : TypedWorld) : forDispatch w (MktBufStepLaw w.progId signers a a') :=
  fun b i p e g h r x y => (core_dispatch_mktStepLaws w b i p e g h r x y).2

private theorem bufResolvedSweep_authed_buffer_ge {a1 a2 : ChainAcct} (hSw : BufResolvedSweep a1 a2)
    (hNz : acctMktBufferAuth a1 ≠ Pubkey.zero) : (acctMktBuffer a1).toNat ≤ (acctMktBuffer a2).toNat := by
  have hPre : (bufPreSweep a1 a2).buffer = acctMktBuffer a1 ∧
      (bufPreSweep a1 a2).bufferAuth = acctMktBufferAuth a1 := by
    dsimp only [bufPreSweep, Core.Kernels.Specs.bufPreSweepM]
    split
    all_goals exact ⟨rfl, rfl⟩
  have hEq := congrArg (·.buffer) hSw.2.2.2.2.2
  split at hEq
  · dsimp only [bufPreSweep] at hPre
    have hb : decide ((Core.Kernels.Specs.bufPreSweepM (Market.readBytes a1.data)
        (Market.readBytes a2.data)).bufferAuth ≠ Pubkey.zero) = true := decide_eq_true (hPre.2 ▸ hNz)
    rw [hb, PromiseCoreWaveHandlersTrade.dustSweepSpec_buf, hPre.1] at hEq
    exact Nat.le_of_eq (congrArg UInt64.toNat hEq.symm)
  · exact Nat.le_of_eq (congrArg UInt64.toNat (hEq.trans hPre.1).symm)
/-- When `bufferAuth` is nonzero and does not sign, `Core.dispatch` (all 21 opcodes) lowers `buffer` only by the
    exact increase in `cumBadDebtPaid`. -/
theorem core_dispatch_buf_drop_only_authed_or_badDebt (w : TypedWorld) (poolKey : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.TxVaultScope c metas signers ix hCpi)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a')
    (live1 : isLiveMktAcct w.progId a) (live2 : isLiveMktAcct w.progId a')
    (auth : acctMktBufferAuth a = poolKey) (poolNZ : poolKey ≠ Pubkey.zero) (noSig : poolKey ∉ signers)
    (noBadDebt : acctMktCumBadDebtPaid a' = acctMktCumBadDebtPaid a) :
    (acctMktStatus a = STATUS_RESOLVED → acctMktStatus a' = STATUS_RESOLVED) ∧
      (acctMktBuffer a).toNat ≤ (acctMktBuffer a').toNat := by
  obtain ⟨resMono, -, hRest⟩ := core_dispatch_mktBufStepLaw w hB hInv hPol h22 hSig hScope run ha ha' live1 live2
  refine ⟨resMono, ?_⟩
  rcases hRest with ⟨_, sig, _⟩ | ⟨hLe, _⟩ | ⟨hLe, -, hEq, _⟩ | hSw
  · exact absurd (auth ▸ sig) noSig
  · exact hLe
  · have := congrArg UInt64.toNat (noBadDebt ▸ hEq)
    rw [UInt64.toNat_add, MathAuto.toNat_sub_eq hLe] at this
    grind
  · exact bufResolvedSweep_authed_buffer_ge hSw (auth ▸ poolNZ)
end Ops

/-! ### Share conservation on compiled traces -/
open Percolator.Verify.PromiseInsuranceLp (Ledger ins_lp_share_conservation_compiled)
/-- Compiled insurance pool step (`ModuleInsStep` or committed `Core.dispatch` at market `k`). -/
inductive CompiledInsStep (w : TypedWorld) (poolKey : Pubkey) (maxFrontBps : Nat) : Ledger → Ledger → Prop
  | module {st1 st2 : Ledger} (h : ModuleInsStep w.progId poolKey st1 st2) :
      CompiledInsStep w poolKey maxFrontBps st1 st2
  | core {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
      {sPost : SvmState} {k : Pubkey} {m1 m2 : ChainAcct} {S : Nat} (bounds : AgaveTxBounds c metas signers ix)
      (inv : w.Inv c) (policy : CpiPolicyAgave w.progId hCpi) (guard : Token2022NoOwnerEscalation w.progId hCpi)
      (sigs : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (scope : w.TxVaultScope c metas signers ix hCpi)
      (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
      (pre : c.accts k = some m1) (post : (commitTx c metas signers sPost).accts k = some m2)
      (live1 : isLiveMktAcct w.progId m1) (live2 : isLiveMktAcct w.progId m2)
      (auth : acctMktInsuranceAuth m1 = poolKey) (poolNZ : poolKey ≠ Pubkey.zero) (noSig : poolKey ∉ signers)
      (cap : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
      CompiledInsStep w poolKey maxFrontBps
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED))
/-- A compiled step is a `CombinedInsStep` with `MktInsStepLaw` discharged from the compiled run. -/
theorem CompiledInsStep.combined {w : TypedWorld} {poolKey : Pubkey} {maxFrontBps : Nat} {st1 st2 : Ledger}
    (h : CompiledInsStep w poolKey maxFrontBps st1 st2) : CombinedInsStep w.progId poolKey maxFrontBps st1 st2 := by
  cases h with
  | module h => exact .module h
  | core bounds inv policy guard sigs scope run pre post live1 live2 auth poolNZ noSig cap =>
    exact .coreMktStep (core_dispatch_mktInsStepLaw w bounds inv policy guard sigs scope run pre post) live1 live2
      auth poolNZ noSig cap
/-- **Unconditional insurance LP share conservation on compiled traces (0 `MktInsStepLaw` premise).** -/
theorem ins_lp_share_conservation_unconditional_core {w : TypedWorld} {poolKey : Pubkey} {bps : Nat} {a b : Ledger}
    (hTr : Star (CompiledInsStep w poolKey bps) a b) (hRes : a.2.2.2 = true → a.2.1 = 0) (hS : 0 < a.2.2.1)
    (hLive : b.2.2.2 = false) : 0 < b.2.2.1 ∧ (a.1 + a.2.1) * b.2.2.1 ≤ (b.1 + b.2.1) * a.2.2.1 := by
  refine ins_lp_share_conservation_compiled (percProgId := w.progId) (poolKey := poolKey) (bps := bps) ?_ hRes hS
    hLive
  clear hRes hS hLive
  induction hTr with
  | refl => exact .refl _
  | snoc _ step ih => exact .snoc ih step.combined

/-! ### Non-bad-debt buffer LP share conservation on compiled traces (`MktBufStepLaw` across 21/21 Core opcodes) -/
/-- Buffer pool ledger state: `(bufferCash, totalShares, resolved)`. -/
abbrev BufLedger := Nat × Nat × Bool
private abbrev bufPoolState (s : SvmState) (market pool : AccountView) : BufLedger :=
  ((s.readU64 (market.dataPtr + MktOff.buffer)).toNat, (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat,
    decide (s.readU8 (market.dataPtr + MktOff.status) = STATUS_RESOLVED))
/-- One InsuranceModule `Deposit` / `Withdraw` on a buffer pool (`poolKind = 1`), run on a serialized tx. -/
inductive ModuleBufStep (percProgId poolKey : Pubkey) : BufLedger → BufLedger → Prop
  | modDeposit {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {txIx : ByteArray} {txPid : Pubkey}
      {cpi : VerifyCpiHandler} {s s' : SvmState} {a : InsLiquidityAccounts}
      (tx : s = serializeTxWithCpi c metas signers txIx txPid cpi) (bounds : AgaveTxBounds c metas signers txIx)
      (kind : peekPoolKind ACC_MEM_LO s = .ok 1 s) (run : handleDeposit ACC_MEM_LO s = .ok () s')
      (parse : a.Parsed ACC_MEM_LO s) (pool : accKey s a.pool = poolKey) (core : accKey s a.core = percProgId)
      (init : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : LiquidityLayout s a.pool a.receipt a.dex a.market a.core
        [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram]
        [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram])
      (contract : CoreBufDepositCpiContract percProgId cpi) :
      ModuleBufStep percProgId poolKey (bufPoolState s a.market a.pool) (bufPoolState s' a.market a.pool)
  | modWithdraw {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {txIx : ByteArray} {txPid : Pubkey}
      {cpi : VerifyCpiHandler} {s s' : SvmState} {a : InsLiquidityAccounts}
      (tx : s = serializeTxWithCpi c metas signers txIx txPid cpi) (bounds : AgaveTxBounds c metas signers txIx)
      (kind : peekPoolKind ACC_MEM_LO s = .ok 1 s) (run : handleWithdraw ACC_MEM_LO s = .ok () s')
      (parse : a.Parsed ACC_MEM_LO s) (pool : accKey s a.pool = poolKey) (core : accKey s a.core = percProgId)
      (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId))
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (contract : CoreBufWithdrawCpiContract percProgId cpi) :
      ModuleBufStep percProgId poolKey (bufPoolState s a.market a.pool) (bufPoolState s' a.market a.pool)
/-- One non-bad-debt `Core.dispatch` step at market `k` whose nonzero `bufferAuth` does not sign. Assumes NO `w.Inv`
    per step — `core_buf_trace_preserves` derives `w.Inv` along multi-tx Core traces from `w.Inv c0`. -/
inductive CompiledCoreBufStep (w : TypedWorld) (poolKey k : Pubkey) : AccountDb → AccountDb → Prop
  | step {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
      {sPost : SvmState} {m1 m2 : ChainAcct} (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgave w.progId hCpi) (guard : Token2022NoOwnerEscalation w.progId hCpi)
      (sigs : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (scope : w.TxVaultScope c metas signers ix hCpi)
      (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
      (pre : c.accts k = some m1) (post : (commitTx c metas signers sPost).accts k = some m2)
      (live1 : isLiveMktAcct w.progId m1) (live2 : isLiveMktAcct w.progId m2)
      (auth : acctMktBufferAuth m1 = poolKey) (poolNZ : poolKey ≠ Pubkey.zero) (noSig : poolKey ∉ signers)
      (noBadDebt : acctMktCumBadDebtPaid m2 = acctMktCumBadDebtPaid m1) :
      CompiledCoreBufStep w poolKey k c (commitTx c metas signers sPost)
/-- Along any multi-tx trace of `CompiledCoreBufStep` starting from `w.Inv c0`, every intermediate and final state
    satisfies `w.Inv` (derived via `TypedChainStep.facts (core_wave_handlers w)`) and `buffer` never drops. -/
theorem core_buf_trace_preserves {w : TypedWorld} {poolKey k : Pubkey} {c0 cN : AccountDb}
    (tr : Star (CompiledCoreBufStep w poolKey k) c0 cN) (hInv0 : w.Inv c0) :
    w.Inv cN ∧ ∀ m0 mN, c0.accts k = some m0 → cN.accts k = some mN →
      (acctMktBuffer m0).toNat ≤ (acctMktBuffer mN).toNat := by
  induction tr with
  | refl => exact ⟨hInv0, fun m0 mN h0 hN => by
      cases Option.some.inj (h0.symm.trans hN)
      exact Nat.le_refl _⟩
  | snoc _ step ih =>
    obtain ⟨hInv, hBuf⟩ := ih
    cases step with
    | @step metas signers ix hCpi sPost m1 m2 bounds policy guard sigs scope run pre post live1 live2 auth poolNZ
        noSig noBadDebt =>
      obtain ⟨o, code, hRun⟩ := routeOK bounds run
      have hInv' : w.Inv (commitTx _ metas signers sPost) :=
        ((TypedChainStep.live o _ metas signers ix hCpi sPost bounds policy guard sigs hRun
          (scope o sPost code run)).facts (core_wave_handlers w) hInv).1
      have hStep := (core_dispatch_buf_drop_only_authed_or_badDebt w poolKey bounds hInv policy guard sigs scope run
        pre post live1 live2 auth poolNZ noSig noBadDebt).2
      refine ⟨hInv', fun m0 mN h0 hN => ?_⟩
      cases Option.some.inj (post.symm.trans hN)
      exact Nat.le_trans (hBuf m0 m1 h0 pre) hStep
/-- Compiled buffer pool step (`ModuleBufStep` or a multi-tx non-bad-debt Core trace with `w.Inv` at entry). -/
inductive CompiledBufStep (w : TypedWorld) (poolKey : Pubkey) : BufLedger → BufLedger → Prop
  | module {st1 st2 : BufLedger} (h : ModuleBufStep w.progId poolKey st1 st2) : CompiledBufStep w poolKey st1 st2
  | coreTrace {c0 cN : AccountDb} {k : Pubkey} {m0 mN : ChainAcct} {S : Nat}
      (hInv0 : w.Inv c0) (tr : Star (CompiledCoreBufStep w poolKey k) c0 cN)
      (h0 : c0.accts k = some m0) (hN : cN.accts k = some mN) :
      CompiledBufStep w poolKey
        ((acctMktBuffer m0).toNat, S, decide (acctMktStatus m0 = STATUS_RESOLVED))
        ((acctMktBuffer mN).toNat, S, decide (acctMktStatus mN = STATUS_RESOLVED))
private theorem moduleBufStep_conserves {percProgId poolKey : Pubkey} {st1 st2 : BufLedger}
    (h : ModuleBufStep percProgId poolKey st1 st2) (hS : 0 < st1.2.1) :
    0 < st2.2.1 ∧ st1.1 * st2.2.1 ≤ st2.1 * st1.2.1 := by
  cases h with
  | @modDeposit c ms sg ix pid cpi _ s' a tx bounds kind run parse _ core init layout contract =>
    subst tx
    obtain ⟨_, parse', _, tail⟩ := tx_insDeposit_refines_gen bounds kind run
    cases parse.unique parse'
    rw [core] at tail
    obtain ⟨minted, newTotSh, hAllow, hB', _, _, hS', _, _, _, hPr, _⟩ := tail layout contract
    rcases hPr with ⟨hS0, _⟩ | ⟨_, _, _, _, hMLe, hNew⟩
    · exact absurd hS0 (Nat.ne_of_gt init)
    · have hCash := (congrArg UInt64.toNat hB').trans (u64_add_toNat_noWrap hAllow)
      rw [poolCashOff_one] at hCash
      simp only [show (1 : UInt8) = 0 ↔ False by decide, ↓reduceIte] at hMLe
      have hNav := (deposit_at_combined_nav_preserves_both
        ((serializeTxWithCpi c ms sg ix pid cpi).readU64 (a.market.dataPtr + MktOff.buffer)).toNat 0
        ((serializeTxWithCpi c ms sg ix pid cpi).readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat
        ((serializeTxWithCpi c ms sg ix pid cpi).readU64 (a.ix.ptr + 1)).toNat).2
      dsimp only
      rw [hS', hNew, hCash]
      exact ⟨by omega, Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hMLe _)) hNav⟩
  | @modWithdraw _ _ _ _ _ _ _ s' a tx bounds kind run parse _ core own len magic mktId burn
      layout contract =>
    subst tx
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, pc, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, _, _, ref⟩ := (tx_buffer_pool_withdraw_cpi_op25 bounds kind run).1
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, pc, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, facts⟩ := ref own len magic mktId layout contract
    obtain ⟨_, _, _, _, _, _, _, _, _, hS', _, _, _, hInq⟩ := facts
    refine ⟨?_, (hInq burn).2.1⟩
    dsimp only
    rw [hS']
    exact Nat.sub_pos_of_lt burn
/-- **Non-bad-debt buffer LP share conservation on compiled traces** (`MktBufStepLaw` discharged across 21/21 Core
    opcodes, `w.Inv` derived along Core traces from `w.Inv c0` via `core_wave_handlers`). Holds ONLY while
    `cumBadDebtPaid` does not rise along Core segments (`noBadDebt` guard in `CompiledCoreBufStep`): bad-debt
    shortfalls intentionally spend the buffer. -/
theorem buf_lp_share_conservation_noBadDebt_core {w : TypedWorld} {poolKey : Pubkey} {a b : BufLedger}
    (hTr : Star (CompiledBufStep w poolKey) a b) (hS : 0 < a.2.1) : 0 < b.2.1 ∧ a.1 * b.2.1 ≤ b.1 * a.2.1 := by
  induction hTr with
  | refl => exact ⟨hS, Nat.le_refl _⟩
  | snoc _ step ih =>
    obtain ⟨hPos, hLe⟩ := ih
    cases step with
    | module h =>
      obtain ⟨hPos', hLe'⟩ := moduleBufStep_conserves h hPos
      exact ⟨hPos', ratio_trans hPos hLe hLe'⟩
    | coreTrace hInv0 tr h0 hN =>
      have hB := (core_buf_trace_preserves tr hInv0).2 _ _ h0 hN
      exact ⟨hPos, ratio_trans hPos hLe (Nat.mul_le_mul_right _ hB)⟩
end Percolator.Verify.PromiseCoreMktInsLaw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreMktInsLaw."
