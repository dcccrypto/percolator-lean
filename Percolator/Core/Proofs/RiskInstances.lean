import Percolator.Core.Audit.Risk
import Percolator.Core.Proofs.Withdraw
import Percolator.Core.Proofs.TradeAndLiq
import Percolator.Core.Proofs.LiquidateDslHealthyReject
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Audit.ExitStepShort
import Percolator.Audit.ExitStepInstances
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.RiskInstances

B4 `RiskGatedLegOp` instantiations and thin risk-gate corollaries (`percolator-lean#332`):
1. `op7_parse_short` and `op7_parse_alias`: Op 7 (`IxOp.withdrawCollateral`) parser rejection arms
   for `ms.length < 7` and `DupViolates (fun _ : Fin 7 => .distinct) ms` over `AgaveTxBounds`
   (without `LocalTxSetup`).
2. `op7_flat_riskGatedLegOp`: `RiskGatedLegOp` instance for Op 7 (`WithdrawCollateral`) on the
   restricted flat-portfolio domain `op7FlatPre`, over `coreDispatch .classic`, reusing
   `withdrawCollateralBooksAndOwner_proved` and `op7_flat_withdraw_exists`.
3. `op7_open_im_gate_of_ok`: open-leg Op 7 IM-gate read-off (`PortfolioHeaderImOk` and
   `PortfolioImOk`).
4. Thin corollaries connecting `Risk.lean` to Op 11 mode 0 (`op11_mode0_im_gate_of_ok`) and
   Op 12 healthy-portfolio rejection (`op12_rejects_healthy_perLeg_or_stale`).
-/

set_option autoImplicit false

namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto
open LeanSVM.Verify.CpiReadback LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.VaultOps Percolator.Audit
open Percolator.Verify.PromiseCoreFlatWithdrawFwd
open Percolator.Verify.TypedChainComposition

/-! ### 1. Op 7 (`IxOp.withdrawCollateral`) Dispatch & Parser Rejection Arms -/

private theorem dispatch_op7_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleWithdrawCollateral ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hSzLt : ix.size < 2 ^ 64 := by
    have := hB.2.2
    change ix.size < 2 ^ 64
    omega
  have hLen1 : 1 ≤ (UInt64.ofNat ix.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
    exact hPos
  have hByte : (serializeTx c ms sg ix pid).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) = byteArrayRead ix 0 := by
    have h0 := serializeTx_ix_byte c ms sg ix pid hB.2.2 hPos
    change (serializeTx c ms sg ix pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 at h0
    rw [u64_add_0] at h0
    exact h0
  rw [dispatch_eq_route hv.parseIxOnly_valid hLen1, hByte, hOp]
  rfl

private theorem op7_parse_reject {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral)
    (hNo : ∀ r t, LeanSVM.Verify.parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts
      (serializeTx c ms sg ix pid) ≠ .ok r t) :
    (coreDispatch .classic).ok c pid ms sg ix = false ∧
    ((coreDispatch .classic).run c pid ms sg ix).accts = c.accts := by
  have hErr : ∃ e t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t := by
    rw [dispatch_op7_bounds hB hPos hOp]
    unfold handleWithdrawCollateral
    exact err_of_bind_parse hNo
  obtain ⟨e, t, hE⟩ := hErr
  have hExec : (coreDispatch .classic).exec c pid ms sg ix = .err e t := by
    unfold ProgramDispatch.exec coreDispatch TokenFlavor.handler
    rw [serializeTxWithCpi_default]
    exact hE
  simp [ProgramDispatch.ok, ProgramDispatch.run, hExec, Contract.succeeded, VerifiedCpiHandler.commitStep]

private theorem parseStrict7Trail_short {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (short : ms.length < 7)
    (dupErr : UInt64) :
    ∀ r t, LeanSVM.Verify.parseStrict7Trail ACC_MEM_LO dupErr (serializeTx c ms sg ix pid) ≠ .ok r t := by
  unfold LeanSVM.Verify.parseStrict7Trail
  exact count_short (k := 7) hB short (by decide) rfl _ _

private theorem parseStrict7Trail_alias {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (hLen : 7 ≤ ms.length)
    (hAl : StrictInput.Aliased 7 ms) (dupErr : UInt64) :
    ∀ r t, LeanSVM.Verify.parseStrict7Trail ACC_MEM_LO dupErr (serializeTx c ms sg ix pid) ≠ .ok r t := by
  intro r t h
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  rcases r with ⟨a0, a1, a2, a3, a4, a5, a6, ts, tc, ixD, pEnd⟩
  obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, _, rfl, rfl,
    m0, m1, m2, m3, m4, m5, m6⟩ := hv.parseStrict7Trail_ok h
  apply hAl
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt
  simp only [List.length_map, List.length_take] at hi hj
  have hSpecs : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hNd : ∀ (k : Nat) (hk : k < 7),
      ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m0
    · exact m1
    · exact m2
    · exact m3
    · exact m4
    · exact m5
    · exact m6
  rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
  exact txAccSpecs_nonDup_key_ne c ms sg (i := i) (j := j) (by omega) (by omega)
    (Nat.ne_of_lt hlt) (hNd i (by omega)) (hNd j (by omega))

/-- Op 7 (`IxOp.withdrawCollateral`) rejects transactions with fewer than 7 accounts under
    `AgaveTxBounds`, leaving all chain accounts untouched. -/
theorem op7_parse_short {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (hShort : ms.length < 7) :
    (coreDispatch .classic).ok c pid ms sg ix = false ∧
    ((coreDispatch .classic).run c pid ms sg ix).accts = c.accts :=
  op7_parse_reject hB hPos hOp (parseStrict7Trail_short hB hShort _)

/-- Op 7 (`IxOp.withdrawCollateral`) rejects prefix-aliased transactions (`DupViolates`) under
    `AgaveTxBounds`, leaving all chain accounts untouched. -/
theorem op7_parse_alias {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral)
    (hDup : DupViolates (fun _ : Fin 7 => .distinct) ms) :
    (coreDispatch .classic).ok c pid ms sg ix = false ∧
    ((coreDispatch .classic).run c pid ms sg ix).accts = c.accts := by
  obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
  exact op7_parse_reject hB hPos hOp (parseStrict7Trail_alias hB hLen hAl _)

/-! ### 2. Op 7 (`WithdrawCollateral` Flat) `RiskGatedLegOp` Instantiation -/

/-- Authorization, linkage, and positive-withdrawal guard predicate for Op 7 (`WithdrawCollateral`). -/
def op7Auth (x : Query.Inputs (Fin 7)) (_s : Scope) (_c : Chain) : Prop :=
  let amt := byteArrayReadU64 x.ix 1
  let d0 := Dex.readBytes (x.acct 0).data
  let p0 := PortfolioHeader.readBytes (x.acct 1).data
  9 ≤ x.ix.size ∧ 0 < amt ∧
  x.writable 0 = true ∧ x.writable 1 = true ∧ x.signer 2 = true ∧
  (x.acct 0).owner = x.pid ∧ (x.acct 0).data.size = Dex.size.toNat ∧ d0.magic = MAGIC_DEX ∧
  (x.acct 1).owner = x.pid ∧ (x.acct 1).data.size = PflOff.size.toNat ∧
  p0.magic = MAGIC_PORTFOLIO ∧ p0.dex = x.key 0 ∧ p0.owner = x.key 2 ∧
  (x.key 6 = splTokenProgId ∨ x.key 6 = splToken2022ProgId) ∧
  d0.quoteMint = x.key 4 ∧ d0.vaultPda = x.key 5 ∧
  (x.acct 4).owner = x.key 6 ∧ (x.acct 5).owner = x.key 6 ∧
  x.key 3 ≠ x.key 5 ∧ amt ≤ d0.totalCapital ∧ amt ≤ d0.vaultBalance

/-- Spec-level open-leg oracle predicate for Op 7 (`WithdrawCollateral`), see
    `PortfolioOpenLegsOracleFresh`. It is not the compiled gate, and is vacuous under `op7FlatPre`. -/
def op7Fresh (x : Query.Inputs (Fin 7)) (s : Scope) (c : Chain) : Prop :=
  PortfolioOpenLegsOracleFresh c (x.acct 1).data (s.metas.drop 7)

/-- Initial-margin gate for Op 7 (`WithdrawCollateral`), excluding unrealized `posPnl`. -/
def op7Gate (_h : HealthNotion) (x : Query.Inputs (Fin 7)) (_s : Scope) (_c : Chain) : Prop :=
  let amt := byteArrayReadU64 x.ix 1
  let p0 := PortfolioHeader.readBytes (x.acct 1).data
  amt ≤ p0.capital ∧ PortfolioHeaderImOk { p0 with capital := p0.capital - amt }

/-- SPL Token CPI effect descriptor for Op 7 (`vault → dest`, PDA authority = `vault`). -/
def op7EffSpec : SplEffectSpec 7 where
  flavor := .classic
  src    := 5
  dst    := 3
  auth   := 5
  amt    := fun x _ => byteArrayReadU64 x.ix 1
  pda    := fun pid k => ∃ (dex : Pubkey) (bump : UInt8),
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dex bump) (pubkeyToBytes pid) = pubkeyToBytes k ∧
    ConcreteIsOffCurvePda k

/-- Postcondition relation for a passing Op 7 (`WithdrawCollateral`) transaction. -/
def op7Post (x : Query.Inputs (Fin 7)) (_s : Scope) (c : Chain)
    (accts' : Pubkey → Option ChainAcct) : Prop :=
  let amt := byteArrayReadU64 x.ix 1
  let d0 := Dex.readBytes (x.acct 0).data
  let p0Data := (x.acct 1).data
  let p0 := PortfolioHeader.readBytes p0Data
  ∃ c' : Chain, c'.accts = accts' ∧
    ∃ d' p', accts' (x.key 0) = some d' ∧ accts' (x.key 1) = some p' ∧
      Dex.readBytes d'.data =
        { d0 with vaultBalance := d0.vaultBalance - amt, totalCapital := d0.totalCapital - amt } ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      PortfolioHeader.readBytes p'.data = { p0 with capital := p0.capital - amt } ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → legAt p'.data j = legAt p0Data j) ∧
      vaultFrame4 c c' (x.key 0) (x.key 1) (x.key 5) (x.key 3) ∧
      splV1Flow c c' (x.key 5) (x.key 3) (x.key 0) (x.key 1) amt

/-- Restricted domain of the flat Op 7 (`WithdrawCollateral`) instance.

    Static setup: `VaultLive`, `Funded`, a program other than Token-2022, size bounds, exactly the
    `withdrawMetas` account list (so no trailing markets) and the single owner signer.
    `withdrawMetas` pins slot 6 to classic SPL Token, so the Token-2022 arm of `op7Auth` is
    outside this domain.

    Domain restrictions that are NOT characterized as runtime rejections: every leg is inactive,
    the margin sum `(capital - amt) + totalLockedMm` does not overflow `u64`, `SplTransferFacts`
    holds (token account layout, mint, authority, `amt ≤` the vault token account's `splAmount`, no
    destination overflow),
    and the vault is the off-curve dex vault PDA. The instance says nothing about transactions
    outside this domain. -/
def op7FlatPre (x : Query.Inputs (Fin 7)) (s : Scope) (c : Chain) : Prop :=
  let amt := byteArrayReadU64 x.ix 1
  let d0 := Dex.readBytes (x.acct 0).data
  let p0 := PortfolioHeader.readBytes (x.acct 1).data
  VaultLive c s.metas ∧ Funded c s.metas ∧ s.program ≠ splToken2022ProgId ∧
  (∀ m ∈ s.metas, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH) ∧
  x.ix.size ≤ PACKET_DATA_SIZE ∧
  s.metas = _root_.Percolator.Verify.PromiseCoreFlatWithdrawFwd.withdrawMetas
    (x.key 0) (x.key 1) (x.key 2) (x.key 3) (x.key 4) (x.key 5) ∧
  s.signers = [x.key 2] ∧
  (∀ j : Nat, j < MAX_LEGS.toNat → (legAt (x.acct 1).data j).active = 0) ∧
  (p0.capital - amt).toNat + p0.totalLockedMm.toNat < 2 ^ 64 ∧
  SplTransferFacts (x.acct 5) (x.acct 4) (x.acct 3) (x.key 4) (x.key 5) amt d0.decimals ∧
  pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (x.key 0) d0.vaultBump) (pubkeyToBytes s.program) =
    pubkeyToBytes (x.key 5) ∧
  ConcreteIsOffCurvePda (x.key 5)

private theorem localTxSetup_of_prefix7 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hLenEq : ms.length = 7)
    (hSizes : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hIxSz : ix.size ≤ PACKET_DATA_SIZE)
    (S : PrefixWithDup 7 (fun _ => .distinct) c ms sg ix pid) :
    LocalTxSetup c ms sg ix pid := by
  have hTake : ms.take 7 = ms := List.take_of_length_le (Nat.le_of_eq hLenEq)
  have hNd : (ms.map TxAccMeta.key).Nodup := by
    have hU := S.toStrict.unique
    rw [hTake] at hU
    exact hU
  have hCnt : ms.length ≤ MAX_TX_ACCOUNTS := by
    rw [hLenEq]
    decide
  exact ⟨hSizes, hCnt, hIxSz, hNd⟩

private theorem flatFresh_of_idle {c : Chain} {pData : ByteArray} {trail : List TxAccMeta}
    (hIdle : ∀ j : Nat, j < MAX_LEGS.toNat → (legAt pData j).active = 0) :
    PortfolioOpenLegsOracleFresh c pData trail := by
  intro j hj l hOpen
  have hAct : (legAt pData j).active = 0 := hIdle j hj
  change isOpenLeg (legAt pData j) = true at hOpen
  unfold isOpenLeg at hOpen
  rw [hAct] at hOpen
  cases hOpen

private theorem coreOk_eq_dispatch {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} :
    (coreDispatch .classic).ok c pid ms sg ix = coreOk c pid ms sg ix := by
  unfold ProgramDispatch.ok ProgramDispatch.exec coreDispatch TokenFlavor.handler coreOk
  rw [serializeTxWithCpi_default]

private theorem runCore_eq_dispatch {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} :
    (coreDispatch .classic).run c pid ms sg ix = runCore c pid ms sg ix := by
  unfold ProgramDispatch.run ProgramDispatch.exec coreDispatch TokenFlavor.handler runCore executeChainTxn
  rw [serializeTxWithCpi_default]
  cases Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)
  · rfl
  · rfl

/-- **Core Op 7 (`WithdrawCollateral`, flat portfolio)** as a `RiskGatedLegOp` instance over
    `coreDispatch .classic` (`Percolator.Core.dispatch`) for any `health : HealthNotion`.

    Restricted to `op7FlatPre`. On this domain `Fresh` is vacuous (no active legs), so success is
    decided by `Auth ∧ Gate`: the forward direction uses neither `Fresh` nor `SplPre`, whose token
    facts are already assumed through `SplTransferFacts`. `SplPre` is recovered on success. -/
theorem op7_flat_riskGatedLegOp (health : HealthNotion) :
    RiskGatedLegOp (coreDispatch .classic) IxOp.withdrawCollateral (fun _ => True)
      (fun _ : Fin 7 => .distinct) health op7FlatPre op7Auth op7Fresh op7Gate
      (some op7EffSpec) op7Post := by
  refine ⟨?_, ?_, ?_⟩
  · intro c pid ms sg ix S hPos hOp _ idx x s cond hPre
    obtain ⟨hLive, hFunded, hNe22, hSizes, hIxSz, hMsEq, hSgEq, hIdle, hNoWrap, hSplF, hPda, hOff⟩ := hPre
    have hMsEq' : ms = _root_.Percolator.Verify.PromiseCoreFlatWithdrawFwd.withdrawMetas
        (x.key 0) (x.key 1) (x.key 2) (x.key 3) (x.key 4) (x.key 5) := hMsEq
    have hLenEq : ms.length = 7 := by
      rw [hMsEq']
      rfl
    have hSetup : LocalTxSetup c ms sg ix pid := localTxSetup_of_prefix7 hLenEq hSizes hIxSz S
    have hIdxEq : ∀ k : Fin 7, (idx k).val = k.val := fun _ => rfl
    have hKeyEq : ∀ k : Fin 7, x.key k = ms[k.val].key := by
      intro k
      simp [x, Query.inputs, hIdxEq k]
    have hAcctEq : ∀ k : Fin 7, x.acct k = c.acctOrEmpty ms[k.val].key := by
      intro k
      simp [x, Query.inputs, hIdxEq k]
    have hBackward : coreOk c pid ms sg ix = true →
        (op7Auth x s c ∧ op7Fresh x s c ∧ op7Gate health x s c ∧ SplPre (some op7EffSpec) x c) ∧
        op7Post x s c (runCore c pid ms sg ix).accts := by
      intro hOk
      obtain ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, d', p', hMs,
        hAmtPos, ⟨hOwn, hCapLe, hMarg⟩, hSgMem, ⟨hVlt, hMint, hTokP, hMintOwn, hVltOwn⟩,
        hTcLe, hVbLe, hdFound, hdRead, hSol, hpFound, ⟨hpRead, hLegsEq⟩, hFrame, hSplFlow⟩ :=
        withdrawCollateralBooksAndOwner_proved c pid ms sg ix hSetup hLive hNe22 hPos hOp hOk
      have hRestNil : rest = [] := by
        have hL := congrArg List.length hMs
        rw [hLenEq] at hL
        cases rest
        · rfl
        · simp at hL
      subst hRestNil
      have hOkRun : ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
          .ok () post := by
        unfold coreOk Contract.succeeded at hOk
        cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
        | err _ _ =>
          rw [hR] at hOk
          cases hOk
        | ok u post =>
          cases u
          exact ⟨post, rfl⟩
      obtain ⟨post, hRun⟩ := hOkRun
      have hH : handleWithdrawCollateral ACC_MEM_LO
          (withFrame .empty
            (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
        change handleWithdrawCollateral ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post
        rw [← dispatch_op7_bounds S.bounds hPos hOp]
        exact hRun
      obtain ⟨b, _, _, _, _, _, hPreGen, hVRes, _, hLink, _, _, _⟩ :=
        Percolator.Verify.AbstractVaultSpecs.handleWithdrawCollateral_complete
          S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid) hNe22 ⟨hLive.1, hLive.2⟩ .empty hH
      have hLen9 : 9 ≤ ix.size := by
        have hH0 : handleWithdrawCollateral ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := hH
        unfold handleWithdrawCollateral at hH0
        obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, hp, hRem⟩ := (bind_ok_iff ..).mp hH0
        obtain ⟨rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
          LeanSVM.Verify.parseStrict7Trail_bundle (s := serializeTx c ms sg ix pid)
            (progId := pid) S.bounds rfl hp
        unfold Query.CpiUpdate2.run at hRem
        obtain ⟨lenReq, _⟩ := SvmPeel.bind_require_ok hRem
        have h9 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true lenReq)
        dsimp only at h9
        have hIxFit : ix.size < 2 ^ 64 := by
          have := S.bounds.2.2
          change ix.size < 2 ^ 64
          omega
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit] at h9
        exact h9
      have hKeyList := congrArg (List.map TxAccMeta.key) (hMs.symm.trans hMsEq')
      simp only [stdVaultMs, _root_.Percolator.Verify.PromiseCoreFlatWithdrawFwd.withdrawMetas,
        List.map_cons, List.map_nil, List.cons.injEq] at hKeyList
      obtain ⟨hKd, hKp, hKo, hKdst, hKm, hKv, hKt, _⟩ := hKeyList
      have hk0 : x.key 0 = dex.key := hKd.symm
      have hk1 : x.key 1 = pfl.key := hKp.symm
      have hk2 : x.key 2 = owner.key := hKo.symm
      have hk3 : x.key 3 = destTok.key := hKdst.symm
      have hk4 : x.key 4 = mint.key := hKm.symm
      have hk5 : x.key 5 = vault.key := hKv.symm
      have hk6 : x.key 6 = tok.key := by
        have h := congrArg (·[6]?) hMsEq'
        simp only [List.getElem?_eq_getElem (by omega : 6 < ms.length),
          _root_.Percolator.Verify.PromiseCoreFlatWithdrawFwd.withdrawMetas,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
        have hM6 : ms[6].key = splTokenProgId := congrArg TxAccMeta.key h
        change ms[6].key = tok.key
        exact hM6.trans hKt.symm
      have ha0 : x.acct 0 = c.acctOrEmpty dex.key := by
        change c.acctOrEmpty (x.key 0) = _
        rw [hk0]
      have ha1 : x.acct 1 = c.acctOrEmpty pfl.key := by
        change c.acctOrEmpty (x.key 1) = _
        rw [hk1]
      have ha3 : x.acct 3 = c.acctOrEmpty destTok.key := by
        change c.acctOrEmpty (x.key 3) = _
        rw [hk3]
      have ha4 : x.acct 4 = c.acctOrEmpty mint.key := by
        change c.acctOrEmpty (x.key 4) = _
        rw [hk4]
      have ha5 : x.acct 5 = c.acctOrEmpty vault.key := by
        change c.acctOrEmpty (x.key 5) = _
        rw [hk5]
      have hM0 : ms[0] = dex := by
        have h := congrArg (·[0]?) hMs
        simp only [List.getElem?_eq_getElem (by omega : 0 < ms.length), stdVaultMs,
          List.getElem?_cons_zero, Option.some.injEq] at h
        exact h
      have hM1 : ms[1] = pfl := by
        have h := congrArg (·[1]?) hMs
        simp only [List.getElem?_eq_getElem (by omega : 1 < ms.length), stdVaultMs,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
        exact h
      have hb0 : b.acct 0 = c.acctOrEmpty dex.key := by
        change c.acctOrEmpty ms[0].key = _
        rw [hM0]
      have hb1 : b.acct 1 = c.acctOrEmpty pfl.key := by
        change c.acctOrEmpty ms[1].key = _
        rw [hM1]
      have hDexOwn : (x.acct 0).owner = x.pid := by
        rw [ha0, ← hb0]
        exact hPreGen.dexOwner
      have hDexSz : (x.acct 0).data.size = Dex.size.toNat := by
        rw [ha0, ← hb0]
        exact hPreGen.dexSize
      have hDexMag : (Dex.readBytes (x.acct 0).data).magic = MAGIC_DEX := by
        rw [ha0, ← hb0]
        exact hPreGen.dexMagic
      have hPflOwn : (x.acct 1).owner = x.pid := by
        rw [ha1, ← hb1]
        exact hPreGen.stOwner
      have hPflSz : (x.acct 1).data.size = PflOff.size.toNat := by
        rw [ha1, ← hb1]
        exact hPreGen.stSize.trans (by decide)
      have hPflMag : (PortfolioHeader.readBytes (x.acct 1).data).magic = MAGIC_PORTFOLIO := by
        rw [ha1, ← hb1]
        exact hPreGen.stMagic
      have hPflDexLink : (PortfolioHeader.readBytes (x.acct 1).data).dex = x.key 0 := by
        have hStR : PortfolioHeader.readBytes (b.acct 1).data = PortfolioHeader.read b.sPre (b.dataPtr 1) :=
          hPreGen.stRead
        rw [ha1, ← hb1, hStR, hk0]
        exact hLink.trans (congrArg TxAccMeta.key hM0)
      have hWrKey : ∀ (k : Fin 7), ⟨x.key k, true⟩ ∈ ms → x.writable k = true := by
        intro k hk
        dsimp only [x, Query.inputs]
        unfold metaIsWritable
        rw [List.any_eq_true]
        exact ⟨⟨x.key k, true⟩, hk, by simp [x, Query.inputs]⟩
      have hWr0 : x.writable 0 = true := hWrKey 0 (by
        rw [hMsEq']
        exact List.mem_cons_self)
      have hWr1 : x.writable 1 = true := hWrKey 1 (by
        rw [hMsEq']
        exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hWr3 : x.writable 3 = true := hWrKey 3 (by
        rw [hMsEq']
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hWr5 : x.writable 5 = true := hWrKey 5 (by
        rw [hMsEq']
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      have hSg2 : x.signer 2 = true := by
        change decide (x.key 2 ∈ sg) = true
        rw [hk2]
        exact decide_eq_true hSgMem
      have hDist35 : x.key 3 ≠ x.key 5 := by
        intro hEq
        have hM := List.pairwise_iff_getElem.mp hSetup.keys
          3 5 (by simp [hLenEq]) (by simp [hLenEq]) (by decide)
        simp only [List.getElem_map] at hM
        have h3 : x.key 3 = ms[3].key := by
          dsimp only [x, Query.inputs]
          rfl
        have h5 : x.key 5 = ms[5].key := by
          dsimp only [x, Query.inputs]
          rfl
        exact hM (h3.symm.trans (hEq.trans h5))
      have hAuth : op7Auth x s c := by
        refine ⟨hLen9, ?_, hWr0, hWr1, hSg2, hDexOwn, hDexSz, hDexMag, hPflOwn, hPflSz,
          hPflMag, hPflDexLink, ?_, ?_, ?_, ?_, ?_, ?_, hDist35, ?_, ?_⟩
        · exact hAmtPos
        · rw [ha1, hk2]
          exact hOwn
        · rw [hk6]
          exact hTokP
        · rw [ha0, hk4]
          exact hMint.symm
        · rw [ha0, hk5]
          exact hVlt.symm
        · rw [ha4, hk6]
          exact hMintOwn
        · rw [ha5, hk6]
          exact hVltOwn
        · rw [ha0]
          exact hTcLe
        · rw [ha0]
          exact hVbLe
      have hFresh : op7Fresh x s c := flatFresh_of_idle hIdle
      have hGate : op7Gate health x s c := ⟨by
        rw [ha1]
        exact hCapLe, by
        unfold PortfolioHeaderImOk
        rw [ha1]
        exact hMarg⟩
      have hK6 : tok.key = splTokenProgId := hKt
      have hSplPre : SplPre (some op7EffSpec) x c := by
        obtain ⟨_, _, hAmtLe, _⟩ := (hSplFlow hK6).2.1.1
        obtain ⟨_, _, hNoOv, _⟩ := (hSplFlow hK6).2.1.2
        refine ⟨hWr5, hWr3, Or.inr ⟨x.key 0, (Dex.readBytes (x.acct 0).data).vaultBump, hPda, hOff⟩, ?_, ?_⟩
        · change byteArrayReadU64 ix 1 ≤ (x.acct 5).splAmount
          rw [ha5]
          exact hAmtLe
        · change (x.acct 3).splAmount.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64
          rw [ha3]
          exact hNoOv
      have hPost : op7Post x s c (runCore c pid ms sg ix).accts := by
        refine ⟨runCore c pid ms sg ix, rfl, d', p', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hk0]
          exact hdFound
        · rw [hk1]
          exact hpFound
        · rw [ha0]
          exact hdRead
        · rw [ha0]
          exact hSol
        · rw [ha1]
          exact hpRead
        · intro j hj
          rw [ha1]
          exact hLegsEq j hj
        · rw [hk0, hk1, hk5, hk3]
          exact hFrame
        · rw [hk0, hk1, hk5, hk3]
          exact (hSplFlow hK6).2
      exact ⟨⟨hAuth, hFresh, hGate, hSplPre⟩, hPost⟩
    have hForward : (op7Auth x s c ∧ op7Fresh x s c ∧ op7Gate health x s c ∧ SplPre (some op7EffSpec) x c) →
        coreOk c pid ms sg ix = true ∧ op7Post x s c (runCore c pid ms sg ix).accts := by
      -- `Fresh` is vacuous for idle legs, and the token facts behind `SplPre` come from
      -- `SplTransferFacts` in `op7FlatPre`, so neither hypothesis is needed here.
      rintro ⟨hAuth, _hFreshVacuous, hGate, _hSplPreInDomain⟩
      obtain ⟨hLen9, hAmtPos, _, _, _, hDexOwn, hDexSz, hDexMag, hPflOwn, hPflSz,
        hPflMag, hPflDex, hPflOwnK, _, hMintEq, hVltEq, _, _, _, hTcLe, hVbLe⟩ := hAuth
      obtain ⟨hCapLe, hMarg⟩ := hGate
      have hPda' : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (x.key 0)
          (Dex.readBytes (c.acctOrEmpty (x.key 0)).data).vaultBump) (pubkeyToBytes pid) =
          pubkeyToBytes (x.key 5) := hPda
      have hIdle' : ∀ j < 8, (portfolioLayout.readSlotBytes (c.acctOrEmpty (x.key 1)).data j).active = 0 :=
        fun j hj => hIdle j hj
      have hNoWrap' : ((PortfolioHeader.readBytes (c.acctOrEmpty (x.key 1)).data).capital -
          byteArrayReadU64 ix 1).toNat +
          (PortfolioHeader.readBytes (c.acctOrEmpty (x.key 1)).data).totalLockedMm.toNat < 2 ^ 64 := hNoWrap
      have hMargU64 : (PortfolioHeader.readBytes (c.acctOrEmpty (x.key 1)).data).totalIm ≤
          (PortfolioHeader.readBytes (c.acctOrEmpty (x.key 1)).data).capital - byteArrayReadU64 ix 1 +
            (PortfolioHeader.readBytes (c.acctOrEmpty (x.key 1)).data).totalLockedMm := by
        apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNoWrap']
        exact hMarg
      have hReady : FlatReady pid (x.key 0) (x.key 2) (x.key 4) (x.key 5)
          (c.acctOrEmpty (x.key 0)) (c.acctOrEmpty (x.key 1))
          (c.acctOrEmpty (x.key 5)) (c.acctOrEmpty (x.key 4)) (c.acctOrEmpty (x.key 3))
          (byteArrayReadU64 ix 1) (Dex.readBytes (c.acctOrEmpty (x.key 0)).data).decimals
          (Dex.readBytes (c.acctOrEmpty (x.key 0)).data).vaultBump :=
        ⟨hDexOwn, hDexSz, hDexMag, hMintEq, hVltEq, rfl, rfl, hVbLe, hTcLe,
         hPflOwn, hPflSz, hPflMag, hPflDex, hPflOwnK, hAmtPos, hCapLe, hNoWrap', hMargU64,
         hIdle', hSplF, hPda', hOff⟩
      have hSgEq' : sg = [x.key 2] := hSgEq
      have hSetup7 : LocalTxSetup c
          (_root_.Percolator.Verify.PromiseCoreFlatWithdrawFwd.withdrawMetas
            (x.key 0) (x.key 1) (x.key 2) (x.key 3) (x.key 4) (x.key 5)) [x.key 2] ix pid := by
        have hS := hSetup
        rw [hMsEq', hSgEq'] at hS
        exact hS
      have hFunded7 : Funded c (_root_.Percolator.Verify.PromiseCoreFlatWithdrawFwd.withdrawMetas
          (x.key 0) (x.key 1) (x.key 2) (x.key 3) (x.key 4) (x.key 5)) := by
        rw [← hMsEq']
        exact hFunded
      obtain ⟨t, hStep, _⟩ := op7_flat_withdraw_exists
        (P := Percolator.Verify.PromiseCoreWindDownCranksFwd.witPolicy) hSetup7
        (fun _ _ => ⟨trivial, id⟩) hFunded7 hReady hOp hLen9 rfl
      have hOk : coreOk c pid ms sg ix = true := by
        unfold coreOk Contract.succeeded
        rw [hMsEq', hSgEq']
        have hRun7 : Percolator.Core.dispatch ACC_MEM_LO
            (serializeTx c (_root_.Percolator.Verify.PromiseCoreFlatWithdrawFwd.withdrawMetas
              (x.key 0) (x.key 1) (x.key 2) (x.key 3) (x.key 4) (x.key 5)) [x.key 2] ix pid) =
            .ok () t := hStep.2
        rw [hRun7]
      exact ⟨hOk, (hBackward hOk).2⟩
    refine ⟨⟨fun hOk => (hBackward (coreOk_eq_dispatch ▸ hOk)).1,
        fun hCond => coreOk_eq_dispatch ▸ (hForward hCond).1⟩,
      ?_, ?_, fun hCond => runCore_eq_dispatch ▸ (hForward hCond).2⟩
    · constructor
      · intro hFalse hCond
        have hTrue := (hForward hCond).1
        rw [coreOk_eq_dispatch, hTrue] at hFalse
        cases hFalse
      · intro hNot
        cases hOk : (coreDispatch .classic).ok c pid ms sg ix with
        | false => rfl
        | true => exact absurd (hBackward (coreOk_eq_dispatch ▸ hOk)).1 hNot
    · intro hNot
      rw [runCore_eq_dispatch]
      unfold runCore executeChainTxn
      dsimp only
      cases hD : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
      | err _ _ => rfl
      | ok u post =>
        exfalso
        have hOk : coreOk c pid ms sg ix = true := by
          unfold coreOk Contract.succeeded
          rw [hD]
        exact hNot (hBackward hOk).1
  · exact fun c pid ms sg ix hB hPos hOp _ hDup => op7_parse_alias hB hPos hOp hDup
  · exact fun c pid ms sg ix hB hPos hOp _ hShort => op7_parse_short hB hPos hOp hShort

/-! ### 3. Open-Leg Op 7 IM Gate & Thin Risk Corollaries for Ops 11 and 12 -/

private theorem foldl_nat_congr {ls : List Nat} (f g : Nat → Nat) (init : Nat)
    (h : ∀ j ∈ ls, f j = g j) :
    ls.foldl (fun acc j => acc + f j) init = ls.foldl (fun acc j => acc + g j) init := by
  induction ls generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons, h a List.mem_cons_self]
    exact ih _ fun j hj => h j (List.mem_cons_of_mem _ hj)

private theorem foldl_step_congr {ls : List Nat} (s1 s2 : Nat → Nat → Nat) (init : Nat)
    (h : ∀ acc j, j ∈ ls → s1 acc j = s2 acc j) :
    ls.foldl s1 init = ls.foldl s2 init := by
  induction ls generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons, h init a List.mem_cons_self]
    exact ih _ fun acc j hj => h acc j (List.mem_cons_of_mem _ hj)

/-- Passing Op 7 (`WithdrawCollateral`, with arbitrary open legs and trailing markets) enforces
    `PortfolioHeaderImOk` on the post-withdrawal portfolio header unconditionally, and full
    `PortfolioImOk` at current marks when `pflTotalsExact` and open-leg `cachedIm = legExpIm` hold. -/
theorem op7_open_im_gate_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hSetup : LocalTxSetup c ms sg ix pid) (hLive : VaultLive c ms)
    (hNe22 : pid ≠ splToken2022ProgId) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (hOk : coreOk c pid ms sg ix = true) :
    ∃ dex pfl owner destTok mint vault tok rest pAcct p',
      ms = stdVaultMs dex pfl owner destTok mint vault tok rest ∧
      c.accts pfl.key = some pAcct ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      PortfolioHeaderImOk (PortfolioHeader.readBytes p'.data) ∧
      (pflTotalsExact pAcct.data →
        sumOpenExpIm c p'.data ≤
          (PortfolioHeader.readBytes p'.data).capital.toNat +
          (PortfolioHeader.readBytes p'.data).totalLockedMm.toNat) := by
  obtain ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, _, p', hMs,
    _, ⟨_, _, hMargNat⟩, _, _, _, _, _, _, _, hpFound, ⟨hpRead, hLegsEq⟩, _⟩ :=
    withdrawCollateralBooksAndOwner_proved c pid ms sg ix hSetup hLive hNe22 hPos hOp hOk
  obtain ⟨dex2, pfl2, owner2, destTok2, mint2, vault2, tok2, rest2, pAcct, hMs2, hpLookup,
    _, _, _, _, _, hImAtMarks⟩ :=
    withdrawCollateralIMAtCurrentMarks_proved c pid ms sg ix hSetup hLive hNe22 hPos hOp hOk
  rw [hMs] at hMs2
  simp only [stdVaultMs, List.cons.injEq] at hMs2
  obtain ⟨_, rfl, _, _, _, _, _, _⟩ := hMs2
  have hPflEq : c.acctOrEmpty pfl.key = pAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hpLookup
  refine ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, pAcct, p', hMs, hpLookup, hpFound,
    ?_, fun hEx => ?_⟩
  · unfold PortfolioHeaderImOk
    rw [hpRead, hPflEq]
    simpa [hPflEq] using hMargNat
  · have hSumEq : sumOpenExpIm c p'.data = sumOpenExpIm c pAcct.data := by
      unfold sumOpenExpIm
      refine foldl_step_congr _ _ 0 fun acc j hj => ?_
      dsimp only
      rw [hLegsEq j (List.mem_range.mp hj), hPflEq]
    rw [hSumEq]
    have hBound := hImAtMarks hEx
    rw [hpRead, hPflEq]
    exact hBound

/-- Thin corollary from `tradeAuthSolvencyAndFrame_proved`: every passing Op 11 (`Trade`) mode 0
    enforces `mktOracleFresh` and `PortfolioHeaderImOk` on both post-trade portfolios. -/
theorem op11_mode0_im_gate_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (hLive : Live c ms)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.trade)
    (hMode : byteArrayRead ix 1 = 0) (hOk : coreOk c pid ms sg ix = true) :
    ∃ dex mkt pflL ownerL pflS ownerS rest m' pL' pS',
      ms = dex :: mkt :: pflL :: ownerL :: pflS :: ownerS :: rest ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      (runCore c pid ms sg ix).accts pflL.key = some pL' ∧
      (runCore c pid ms sg ix).accts pflS.key = some pS' ∧
      mktOracleFresh (Market.readBytes (c.acctOrEmpty mkt.key).data) c.slot ∧
      PortfolioHeaderImOk (PortfolioHeader.readBytes pL'.data) ∧
      PortfolioHeaderImOk (PortfolioHeader.readBytes pS'.data) := by
  obtain ⟨dex, mkt, pflL, ownerL, pflS, ownerS, rest, _, m', pL', pS', hMs,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hm', hpL', hpS', _, _, _, hOpen, _⟩ :=
    tradeAuthSolvencyAndFrame_proved c pid ms sg ix hB hLive hPos hOp hOk
  obtain ⟨_, hFresh, _, hImL, hImS⟩ := hOpen hMode
  exact ⟨dex, mkt, pflL, ownerL, pflS, ownerS, rest, m', pL', pS', hMs, hm', hpL', hpS',
    hFresh, hImL, hImS⟩

/-- Thin corollary from `liquidateRejectsHealthyOrStale_proved`: Op 12 (`Liquidate`) rejects
    stale-oracle or per-leg healthy portfolios (`PortfolioHealthy .perLeg`), leaving all
    accounts unchanged. -/
theorem op12_rejects_healthy_perLeg_or_stale {c : Chain} {pid : Pubkey}
    {dex mkt pfl liqTok mint vault tok : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.liquidate)
    (hBad : ¬ mktOracleFresh (Market.readBytes (c.acctOrEmpty mkt.key).data) c.slot ∨
      PortfolioHealthy .perLeg c (c.acctOrEmpty pfl.key).data mkt.key) :
    coreOk c pid (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix = false ∧
    (runCore c pid (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix).accts =
      c.accts :=
  liquidateRejectsHealthyOrStale_proved c pid dex mkt pfl liqTok mint vault tok rest sg ix hB hPos hOp
    (hBad.elim Or.inl (fun hH => Or.inr (Or.inr fun j hj hA hM hS hR =>
      ⟨(hH j hj hA hM hS hR).1, Or.inl (hH j hj hA hM hS hR).2⟩)))

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Core.Proofs."

end Percolator.Core.Proofs
