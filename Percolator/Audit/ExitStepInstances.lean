import Percolator.Audit.ExitStepProofs
import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Proofs.VaultPayoutsFwd

/-!
# Percolator.Audit.ExitStepInstances

Concrete instantiations of `ExitStepIff` (`percolator-lean#330` B1) over REAL compiled
`Percolator.Core.dispatch` for the 3 authority-gated PDA SPL vault payout opcodes:
- Op 9  (`IxOp.withdrawInsurance`, `VaultOps.handleWithdrawInsurance`),
- Op 21 (`IxOp.claimReward`,       `VaultOps.handleClaimReward`),
- Op 25 (`IxOp.withdrawBuffer`,    `VaultOps.handleWithdrawBuffer`),

in both classic SPL Token v1 (`TokenFlavor.classic`, `defaultCpiHandler`) and dynamic SPL v1 ∨
Token-2022 165B / 170B `ImmutableOwner` ATA (`TokenFlavor.token2022`, `token2022CpiHandler`),
with zero `LocalTxSetup`, full `DupViolates` alias rejection, re-expression of `PayoutSplV1Iff` /
`PayoutSplDyn2022Iff`. Op 9 liveness and solvency are in `Percolator.Audit.ExitStepSolvency`.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplSelfAuth
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.DslLedger
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.VaultOps
open Percolator.Core.Audit Percolator.Core.Proofs
open LeanSVM.Verify.HandlerCpiWriteback (byteArrayReadU64_patch_disjoint)
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs

/-! ### 1. `VaultSlot ↔ Fin 7` Canonical Indexing & `SplEffectSpec` -/

/-- Inverse bijection `VaultSlot → Fin 7` matching `payoutSlotIdx isReward hLen`. -/
def vaultToFin7 (isReward : Bool) : VaultSlot → Fin 7
  | .dex     => 0
  | .state   => 1
  | .auth    => 2
  | .tok     => if isReward then 5 else 3
  | .mint    => if isReward then 3 else 4
  | .vault   => if isReward then 4 else 5
  | .tokProg => 6

/-- Lift `Query.Inputs (Fin 7)` to `Query.Inputs VaultSlot` via `vaultToFin7 isReward`. -/
def vaultInputs (isReward : Bool) (x : Query.Inputs (Fin 7)) : Query.Inputs VaultSlot where
  key      := fun v => x.key (vaultToFin7 isReward v)
  acct     := fun v => x.acct (vaultToFin7 isReward v)
  writable := fun v => x.writable (vaultToFin7 isReward v)
  signer   := fun v => x.signer (vaultToFin7 isReward v)
  ix       := x.ix
  pid      := x.pid

private theorem vaultInputs_eq (isReward : Bool) (c : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (hLen : 7 ≤ ms.length) :
    Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen) =
      vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) := by
  have hFun : payoutSlotIdx isReward hLen = fun v => prefixIndex 7 hLen (vaultToFin7 isReward v) :=
    funext fun v => by
      cases isReward
      all_goals cases v
      all_goals rfl
  rw [hFun]
  rfl

/-- Evaluated payout transfer amount for `payoutV1Handler` / `payoutEffHandler`. -/
def payoutAmtOfEval (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll isReward : Bool) (x : Query.Inputs (Fin 7)) (_slot : UInt64) : UInt64 :=
  match (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
      (vaultInputs isReward x) 0 with
  | .ok (v, _, _, _) => v.amt
  | .error _ => 0

/-- Canonical `SplEffectSpec 7` for `VaultPayoutsDsl` (Op 9 / Op 21 / Op 25). -/
def payoutEffSpec (flavor : TokenFlavor) (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll isReward : Bool) (pda : Pubkey → Pubkey → Prop) : SplEffectSpec 7 where
  flavor := flavor
  src    := vaultToFin7 isReward .vault
  dst    := vaultToFin7 isReward .tok
  auth   := vaultToFin7 isReward .vault
  amt    := payoutAmtOfEval authOff stateBucketOff dexBucketOff allowZeroAll isReward
  pda    := pda

/-- Real `Percolator.Core.dispatch` paired with `flavor.handler`. -/
def coreDispatch (flavor : TokenFlavor) : ProgramDispatch :=
  ⟨Percolator.Core.dispatch, flavor.handler⟩

/-! ### 2. `unpack7` Alias Rejection Helper -/

private theorem parseStrict7_reject_alias {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c ms sg ix) (dupErr : UInt64)
    (hAl : StrictInput.Aliased 7 ms) (hLen : 7 ≤ ms.length) :
    let st := serializeTxWithCpi c ms sg ix pid hCpi
    Input.parseStrict7 ACC_MEM_LO dupErr st = .err dupErr st := by
  intro st
  have hv0 := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hv : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    ValidSerializedInput.of_mem_eq (show st.mem = (serializeTx c ms sg ix pid).mem from rfl) hv0
  have hSpecsLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hP7 := hv.parse7_valid (hSpecsLen.symm ▸ hLen)
  have hFail : ¬ ∀ k : Fin 7,
      st.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k.val) = ABI.nonDupMarker := by
    intro hAll
    apply hAl
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [List.length_map, List.length_take] at hi hj
    have hNd (k : Nat) (hk : k < 7) : ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false :=
      nonDup_of_marker_on_validInput hv (k := k) (by omega) (hAll ⟨k, hk⟩)
    rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
    exact txAccSpecs_nonDup_key_ne c ms sg (i := i) (j := j) (by omega) (by omega)
      (Nat.ne_of_lt hlt) (hNd i (by omega)) (hNd j (by omega))
  let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg)
  have hStep : ∀ k, st.mem (p k) = ABI.nonDupMarker → AccountView.requireNonDup (p k) dupErr st = .ok () st :=
    fun k hMk => (AccountView.requireNonDup_ok_iff _ dupErr st st).mpr ⟨hMk, rfl⟩
  have hErr : ∀ k, st.mem (p k) ≠ ABI.nonDupMarker → AccountView.requireNonDup (p k) dupErr st = .err dupErr st :=
    fun k hNe => requireNonDup_rejects_dup_preserves_state _ _ _ hNe
  unfold Input.parseStrict7
  rw [bind_ok hP7]
  dsimp only
  by_cases h0 : st.mem (p 0) = ABI.nonDupMarker
  · rw [bind_ok (hStep 0 h0)]
    by_cases h1 : st.mem (p 1) = ABI.nonDupMarker
    · rw [bind_ok (hStep 1 h1)]
      by_cases h2 : st.mem (p 2) = ABI.nonDupMarker
      · rw [bind_ok (hStep 2 h2)]
        by_cases h3 : st.mem (p 3) = ABI.nonDupMarker
        · rw [bind_ok (hStep 3 h3)]
          by_cases h4 : st.mem (p 4) = ABI.nonDupMarker
          · rw [bind_ok (hStep 4 h4)]
            by_cases h5 : st.mem (p 5) = ABI.nonDupMarker
            · rw [bind_ok (hStep 5 h5)]
              exact StrictInput.bind_error (hErr 6 fun h6 => hFail fun
                | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
                | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6)
            · exact StrictInput.bind_error (hErr 5 h5)
          · exact StrictInput.bind_error (hErr 4 h4)
        · exact StrictInput.bind_error (hErr 3 h3)
      · exact StrictInput.bind_error (hErr 2 h2)
    · exact StrictInput.bind_error (hErr 1 h1)
  · exact StrictInput.bind_error (hErr 0 h0)

private theorem payout_parse_reject {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll isReward : Bool)
    (hRouteOp : ∀ s, route op ACC_MEM_LO s =
      (if isReward then runReward7 else runVault7)
        (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO s)
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hFail : ∀ r t, Input.parseStrict7 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c ms sg ix pid hCpi) ≠ .ok r t) :
    let P : ProgramDispatch := ⟨Percolator.Core.dispatch, hCpi⟩
    P.ok c pid ms sg ix = false ∧ (P.run c pid ms sg ix).accts = c.accts := by
  intro P
  let st := serializeTxWithCpi c ms sg ix pid hCpi
  obtain ⟨e, t, hErr⟩ : ∃ e t, P.exec c pid ms sg ix = .err e t := by
    change ∃ e t, Percolator.Core.dispatch ACC_MEM_LO st = .err e t
    rw [dispatch_route_mem hB (show st.mem = (canonical hB pid).sPre.mem from rfl) hPos,
      hOp, hRouteOp st]
    cases h7 : Input.parseStrict7 ACC_MEM_LO PErr.aliasedAccounts st with
    | ok r t => exact absurd h7 (hFail r t)
    | err e t =>
      cases isReward with
      | false =>
        refine ⟨e, t, ?_⟩
        exact err_bind (err_bind h7)
      | true =>
        refine ⟨e, t, ?_⟩
        exact err_bind (err_bind h7)
  simp [ProgramDispatch.ok, ProgramDispatch.run, hErr, Contract.succeeded, commitStep]

/-! ### 3. Shared Parameterized `ExitStepIff` Proofs for `VaultPayoutsDsl` -/

private theorem splModelPred_iff_payoutPre (flavor : TokenFlavor)
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (hLen : 7 ≤ ms.length) (pda : Pubkey → Pubkey → Prop) :
    let idx := payoutSlotIdx isReward hLen
    let xv := Query.inputs c ms sg ix pid idx
    let x7 := Query.inputs c ms sg ix pid (prefixIndex 7 hLen)
    let hv := payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll
    SplModelPred hv payoutSplCall xv 0 ⟨pid, ms, sg⟩ pda ↔
      (hv.eval (vaultInputs isReward x7) 0).isOk = true ∧
        SplPre (some (payoutEffSpec flavor authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) x7 c := by
  intro idx xv x7 hv
  have hXv : xv = vaultInputs isReward x7 := vaultInputs_eq isReward c ms sg ix pid hLen
  have hAmtOf : ∀ {v res fs₁ fs₂}, hv.eval (vaultInputs isReward x7) 0 = .ok (v, res, fs₁, fs₂) →
      payoutAmtOfEval authOff stateBucketOff dexBucketOff allowZeroAll isReward x7 c.slot = v.amt := by
    intro v res fs₁ fs₂ hEv
    dsimp only [payoutAmtOfEval]
    rw [show (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
      (vaultInputs isReward x7) 0 = .ok (v, res, fs₁, fs₂) from hEv]
  constructor
  · rintro ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAuth, hLe, hNoOv⟩
    have hEv' : hv.eval (vaultInputs isReward x7) 0 = .ok (v, res, fs₁, fs₂) := hXv ▸ hEv
    refine ⟨by simp [hEv', Except.isOk, Except.toBool], ?_⟩
    dsimp only [SplPre, payoutEffSpec]
    rw [hAmtOf hEv']
    exact ⟨by simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall] using hWrS,
      by simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall] using hWrD,
      hAuth.elim
        (fun hM => Or.inl (decide_eq_true (by
          simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall,
            SplTransferCall.authAcct, SplAuthKind.acct] using hM)))
        (fun hP => Or.inr (by
          simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall,
            SplTransferCall.authAcct, SplAuthKind.acct] using hP)),
      by simpa [x7, xv, hXv, vaultInputs, payoutSplCall] using hLe,
      by simpa [x7, xv, hXv, vaultInputs, payoutSplCall] using hNoOv⟩
  · rintro ⟨hIsOk, hWrS, hWrD, hAuth, hLe, hNoOv⟩
    cases hEv : hv.eval (vaultInputs isReward x7) 0 with
    | error e => simp [hEv, Except.isOk, Except.toBool] at hIsOk
    | ok tup =>
      rcases tup with ⟨v, res, fs₁, fs₂⟩
      dsimp only [payoutEffSpec] at hWrS hWrD hAuth hLe hNoOv
      rw [hAmtOf hEv] at hLe hNoOv
      exact ⟨v, res, fs₁, fs₂, hXv ▸ hEv,
        by simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall] using hWrS,
        by simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall] using hWrD,
        hAuth.elim
          (fun hSig => Or.inl (by
            simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall,
              SplTransferCall.authAcct, SplAuthKind.acct] using hSig))
          (fun hPda => Or.inr (by
            simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall,
              SplTransferCall.authAcct, SplAuthKind.acct] using hPda)),
        by simpa [hXv, vaultInputs, payoutSplCall] using hLe,
        by simpa [hXv, vaultInputs, payoutSplCall] using hNoOv⟩

/-- Shared parameterized `ExitStepIff` theorem for `VaultPayoutsDsl` under classic SPL Token v1. -/
theorem payout_exitStep_v1 (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hRouteOp : ∀ s, route op ACC_MEM_LO s =
      (if isReward then runReward7 else runVault7)
        (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO s)
    (pda : Pubkey → Pubkey → Prop) :
    let h := payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll
    ExitStepIff (coreDispatch .classic) op (fun _ : Fin 7 => .distinct)
      (fun x _ _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs isReward x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs isReward x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs isReward x) v x.pid))
      (fun x _ _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
      (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
      (fun x s c => (h.splModel payoutSplCall (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_, fun c pid ms sg ix hB hPos hOp short => ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hPre⟩
    have hIdxEq : idx = prefixIndex 7 S.lenLe := rfl
    have hXv : Query.inputs c ms sg ix pid (payoutSlotIdx isReward S.lenLe) = vaultInputs isReward x := by
      dsimp only [x]
      rw [vaultInputs_eq, hIdxEq]
    have hIff := payout_splV1_prefix_iff op authOff stateBucketOff dexBucketOff allowZeroAll isReward
      hAuthFit hStFit hDexBFit hRouteOp S.lenLe S.toStrict hPos hOp (Or.inl rfl)
      (fun a k hk => hPda a k (hXv ▸ hk))
      (fun v res fs₁ fs₂ hEv => hXv.symm ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv))
    have hPred := splModelPred_iff_payoutPre .classic authOff stateBucketOff dexBucketOff
      allowZeroAll isReward c pid ms sg ix S.lenLe pda
    have hPred' : SplModelPred (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll)
        payoutSplCall (Query.inputs c ms sg ix pid (payoutSlotIdx isReward S.lenLe)) 0 s pda ↔
        ((payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
          (vaultInputs isReward x) 0).isOk = true ∧
          SplPre (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
            x c := by simpa [hIdxEq, x, s] using hPred
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := hIff
    refine ⟨hOk.trans hPred', hErr.trans (not_congr hPred'), fun hN => hRoll (mt hPred'.mp hN),
      fun hP => by simpa [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, hXv] using hCom (hPred'.mpr hP)⟩
  · intro c pid ms sg ix hB hPos hOp hDup
    obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
    refine payout_parse_reject op authOff stateBucketOff dexBucketOff allowZeroAll isReward hRouteOp hB hPos hOp
      fun r t h => ?_
    rw [parseStrict7_reject_alias hB PErr.aliasedAccounts hAl hLen] at h
    cases h
  · exact payout_parse_reject op authOff stateBucketOff dexBucketOff allowZeroAll isReward hRouteOp hB hPos hOp
      (parseStrict7_short hB short _ rfl)

/-- Shared parameterized `ExitStepIff` theorem for `VaultPayoutsDsl` under dynamic SPL v1 ∨
    Token-2022 165B / 170B `ImmutableOwner` ATA (`token2022CpiHandler`). -/
theorem payout_exitStep_dyn2022 (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll allowKyc isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hRouteOp : ∀ s, route op ACC_MEM_LO s =
      (if isReward then runReward7 else runVault7)
        (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO s)
    (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc
    ExitStepIff (coreDispatch .token2022) op (fun _ : Fin 7 => .distinct)
      (fun x _ _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs isReward x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs isReward x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth payoutSplCall allowKyc (vaultInputs isReward x) v x.pid))
      (fun x _ _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
      (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
      (fun x s c => (h.model (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_, fun c pid ms sg ix hB hPos hOp short => ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hPre⟩
    have hIdxEq : idx = prefixIndex 7 S.lenLe := rfl
    have hXv : Query.inputs c ms sg ix pid (payoutSlotIdx isReward S.lenLe) = vaultInputs isReward x := by
      dsimp only [x]
      rw [vaultInputs_eq, hIdxEq]
    have hIff := payout_splDyn2022_prefix_iff op authOff stateBucketOff dexBucketOff
      allowZeroAll allowKyc isReward hAuthFit hStFit hDexBFit hRouteOp S.lenLe S.toStrict hPos hOp
      (fun a k hk => hPda a k (hXv ▸ hk))
      (fun v res fs₁ fs₂ hEv => hXv.symm ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv))
    have hPred := splModelPred_iff_payoutPre .token2022 authOff stateBucketOff dexBucketOff
      allowZeroAll isReward c pid ms sg ix S.lenLe pda
    have hEvalEq : (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).eval
        (vaultInputs isReward x) 0 =
        (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
          (vaultInputs isReward x) 0 := rfl
    have hToCpi : (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).toCpiHandler.eval =
        (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval := rfl
    have hPred' : SplModelPred
        (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).toCpiHandler
        payoutSplCall (Query.inputs c ms sg ix pid (payoutSlotIdx isReward S.lenLe)) 0 s pda ↔
        ((payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).eval
          (vaultInputs isReward x) 0).isOk = true ∧
          SplPre (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff
            allowZeroAll isReward pda)) x c := by
      rw [hEvalEq]
      simpa [hIdxEq, x, s, SplModelPred, hToCpi] using hPred
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := hIff
    refine ⟨hOk.trans hPred', hErr.trans (not_congr hPred'), fun hN => hRoll (mt hPred'.mp hN),
      fun hP => by simpa [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, hXv] using hCom (hPred'.mpr hP)⟩
  · intro c pid ms sg ix hB hPos hOp hDup
    obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
    refine payout_parse_reject op authOff stateBucketOff dexBucketOff allowZeroAll isReward hRouteOp hB hPos hOp
      fun r t h => ?_
    rw [parseStrict7_reject_alias hB PErr.aliasedAccounts hAl hLen] at h
    cases h
  · exact payout_parse_reject op authOff stateBucketOff dexBucketOff allowZeroAll isReward hRouteOp hB hPos hOp
      (parseStrict7_short hB short _ rfl)

/-! ### 4. Core Ops 9 / 21 / 25 `ExitStepIff` Instances & `PayoutSpl*Iff` Bridges -/

/-- **Core Op 9 (`WithdrawInsurance`)** as a `TokenFlavor.classic` `ExitStepIff` instance. -/
theorem withdrawInsurance_exitStep_v1 (pda : Pubkey → Pubkey → Prop) :
    let h := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
    ExitStepIff (coreDispatch .classic) IxOp.withdrawInsurance (fun _ : Fin 7 => .distinct)
      (fun x _ _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs false x) v x.pid))
      (fun x _ _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .classic Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false false pda))
      (fun x s c => (h.splModel payoutSplCall (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_v1 IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
    Dex.totalInsuranceOff false false (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 25 (`WithdrawBuffer`)** as a `TokenFlavor.classic` `ExitStepIff` instance. -/
theorem withdrawBuffer_exitStep_v1 (pda : Pubkey → Pubkey → Prop) :
    let h := payoutV1Handler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false
    ExitStepIff (coreDispatch .classic) IxOp.withdrawBuffer (fun _ : Fin 7 => .distinct)
      (fun x _ _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs false x) v x.pid))
      (fun x _ _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .classic Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false false pda))
      (fun x s c => (h.splModel payoutSplCall (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_v1 IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
    Dex.totalBufferOff false false (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 21 (`ClaimReward`)** as a `TokenFlavor.classic` `ExitStepIff` instance. -/
theorem claimReward_exitStep_v1 (pda : Pubkey → Pubkey → Prop) :
    let h := payoutV1Handler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true
    ExitStepIff (coreDispatch .classic) IxOp.claimReward (fun _ : Fin 7 => .distinct)
      (fun x _ _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs true x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs true x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs true x) v x.pid))
      (fun x _ _ => (h.eval (vaultInputs true x) 0).isOk = true)
      (some (payoutEffSpec .classic Market.rewardRecipientOff Market.rewardAccruedOff
        Dex.totalRewardsOff true true pda))
      (fun x s c => (h.splModel payoutSplCall (vaultInputs true x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_v1 IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true true (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 9 (`WithdrawInsurance`)** as a `TokenFlavor.token2022` dynamic `ExitStepIff` instance. -/
theorem withdrawInsurance_exitStep_dyn2022 (allowKyc : Bool) (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false allowKyc
    ExitStepIff (coreDispatch .token2022) IxOp.withdrawInsurance (fun _ : Fin 7 => .distinct)
      (fun x _ _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth payoutSplCall allowKyc (vaultInputs false x) v x.pid))
      (fun x _ _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.insuranceAuthOff Market.insuranceOff
        Dex.totalInsuranceOff false false pda))
      (fun x s c => (h.model (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_dyn2022 IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
    Dex.totalInsuranceOff false allowKyc false (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 25 (`WithdrawBuffer`)** as a `TokenFlavor.token2022` dynamic `ExitStepIff` instance. -/
theorem withdrawBuffer_exitStep_dyn2022 (allowKyc : Bool) (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false allowKyc
    ExitStepIff (coreDispatch .token2022) IxOp.withdrawBuffer (fun _ : Fin 7 => .distinct)
      (fun x _ _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth payoutSplCall allowKyc (vaultInputs false x) v x.pid))
      (fun x _ _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.bufferAuthOff Market.bufferOff
        Dex.totalBufferOff false false pda))
      (fun x s c => (h.model (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_dyn2022 IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
    Dex.totalBufferOff false allowKyc false (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 21 (`ClaimReward`)** as a `TokenFlavor.token2022` dynamic `ExitStepIff` instance. -/
theorem claimReward_exitStep_dyn2022 (allowKyc : Bool) (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true allowKyc
    ExitStepIff (coreDispatch .token2022) IxOp.claimReward (fun _ : Fin 7 => .distinct)
      (fun x _ _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs true x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs true x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth payoutSplCall allowKyc (vaultInputs true x) v x.pid))
      (fun x _ _ => (h.eval (vaultInputs true x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.rewardRecipientOff Market.rewardAccruedOff
        Dex.totalRewardsOff true true pda))
      (fun x s c => (h.model (vaultInputs true x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_dyn2022 IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true allowKyc true (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-! ### 5. Thin Glue Bridges: `PayoutSpl*Iff` -/

private theorem payoutSplV1Iff_of_exitStep (op : UInt8)
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hInst : ∀ pda,
      let h := payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll
      ExitStepIff (coreDispatch .classic) op (fun _ : Fin 7 => .distinct)
        (fun x _ _ =>
          (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs isReward x) a x.pid k → pda x.pid k) ∧
          (∀ v res fs₁ fs₂, h.eval (vaultInputs isReward x) 0 = .ok (v, res, fs₁, fs₂) →
            SplChainPreV1SelfAuth payoutSplCall (vaultInputs isReward x) v x.pid))
        (fun x _ _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
        (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
        (fun x s c => (h.splModel payoutSplCall (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c)) :
    PayoutSplV1Iff op authOff stateBucketOff dexBucketOff allowZeroAll isReward := by
  intro c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  have hS : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid :=
    PrefixWithDup.ofLocal (fun _ => trivial) S hLen
  have hXv : x = _ := vaultInputs_eq isReward c ms sg ix pid hLen
  have hStep := (hInst pda).1 c pid ms sg ix hS hPos hOp
    ⟨fun a k hk => hPda a k (hXv ▸ hk), fun v res fs₁ fs₂ hEv => hXv ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv)⟩
  have hPred := splModelPred_iff_payoutPre .classic authOff stateBucketOff dexBucketOff
    allowZeroAll isReward c pid ms sg ix hLen pda
  have hCoreOk : coreOk c pid ms sg ix = (coreDispatch .classic).ok c pid ms sg ix := by
    simp [coreOk, coreDispatch, TokenFlavor.handler, ProgramDispatch.ok, ProgramDispatch.exec,
      serializeTxWithCpi_default]
  have hRunCore : (runCore c pid ms sg ix).accts = ((coreDispatch .classic).run c pid ms sg ix).accts := by
    simp only [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, ProgramDispatch.exec, serializeTxWithCpi_default]
    unfold commitStep runCore executeChainTxn
    cases hr : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | ok u t =>
      cases u
      simp [hr]
    | err e t => simp [hr]
  rw [hCoreOk, hRunCore]
  obtain ⟨hOk', hErr', hRoll', hCom'⟩ := hStep
  simp only [resolvedSlotIdx_distinct_eq] at hOk' hErr' hRoll' hCom'
  refine ⟨hOk'.trans hPred.symm, hErr'.trans (not_congr hPred).symm, fun hN => hRoll' (mt hPred.mpr hN),
    fun hP => by simpa [hXv] using hCom' (hPred.mp hP)⟩

/-- Restates `withdrawInsurance_splV1_iff` as a 2-line corollary of `withdrawInsurance_exitStep_v1`. -/
theorem withdrawInsurance_splV1_iff_of_exitStep :
    PayoutSplV1Iff IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
      Dex.totalInsuranceOff false false :=
  payoutSplV1Iff_of_exitStep IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
    Dex.totalInsuranceOff false false withdrawInsurance_exitStep_v1

/-- Restates `withdrawBuffer_splV1_iff` as a 2-line corollary of `withdrawBuffer_exitStep_v1`. -/
theorem withdrawBuffer_splV1_iff_of_exitStep :
    PayoutSplV1Iff IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
      Dex.totalBufferOff false false :=
  payoutSplV1Iff_of_exitStep IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
    Dex.totalBufferOff false false withdrawBuffer_exitStep_v1

/-- Restates `claimReward_splV1_iff` as a 2-line corollary of `claimReward_exitStep_v1`. -/
theorem claimReward_splV1_iff_of_exitStep :
    PayoutSplV1Iff IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
      Dex.totalRewardsOff true true :=
  payoutSplV1Iff_of_exitStep IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true true claimReward_exitStep_v1

private theorem payoutSplDyn2022Iff_of_exitStep (op : UInt8)
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hInst : ∀ allowKyc pda,
      let h := payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc
      ExitStepIff (coreDispatch .token2022) op (fun _ : Fin 7 => .distinct)
        (fun x _ _ =>
          (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs isReward x) a x.pid k → pda x.pid k) ∧
          (∀ v res fs₁ fs₂, h.eval (vaultInputs isReward x) 0 = .ok (v, res, fs₁, fs₂) →
            SplChainPreDynSelfAuth payoutSplCall allowKyc (vaultInputs isReward x) v x.pid))
        (fun x _ _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
        (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
        (fun x s c => (h.model (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c)) :
    PayoutSplDyn2022Iff op authOff stateBucketOff dexBucketOff allowZeroAll isReward := by
  intro allowKyc c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  have hS : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid :=
    PrefixWithDup.ofLocal (fun _ => trivial) S hLen
  have hXv : x = _ := vaultInputs_eq isReward c ms sg ix pid hLen
  have hStep := (hInst allowKyc pda).1 c pid ms sg ix hS hPos hOp
    ⟨fun a k hk => hPda a k (hXv ▸ hk), fun v res fs₁ fs₂ hEv => hXv ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv)⟩
  have hPred' : SplModelPred h.toCpiHandler payoutSplCall x 0 ⟨pid, ms, sg⟩ pda ↔
      (h.eval (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c :=
    splModelPred_iff_payoutPre .token2022 authOff stateBucketOff dexBucketOff allowZeroAll isReward
      c pid ms sg ix hLen pda
  obtain ⟨hOk, hErr, hRoll, hCom⟩ := hStep
  simp only [resolvedSlotIdx_distinct_eq] at hOk hErr hRoll hCom
  refine ⟨hOk.trans hPred'.symm, hErr.trans (not_congr hPred').symm, fun hN => hRoll (mt hPred'.mpr hN),
    fun hP => by simpa [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, hXv] using hCom (hPred'.mp hP)⟩

/-- Restates `withdrawInsurance_splDyn2022_iff` via `withdrawInsurance_exitStep_dyn2022`. -/
theorem withdrawInsurance_splDyn2022_iff_of_exitStep :
    PayoutSplDyn2022Iff IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
      Dex.totalInsuranceOff false false :=
  payoutSplDyn2022Iff_of_exitStep IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
    Dex.totalInsuranceOff false false withdrawInsurance_exitStep_dyn2022

/-- Restates `withdrawBuffer_splDyn2022_iff` via `withdrawBuffer_exitStep_dyn2022`. -/
theorem withdrawBuffer_splDyn2022_iff_of_exitStep :
    PayoutSplDyn2022Iff IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
      Dex.totalBufferOff false false :=
  payoutSplDyn2022Iff_of_exitStep IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
    Dex.totalBufferOff false false withdrawBuffer_exitStep_dyn2022

/-- Restates `claimReward_splDyn2022_iff` via `claimReward_exitStep_dyn2022`. -/
theorem claimReward_splDyn2022_iff_of_exitStep :
    PayoutSplDyn2022Iff IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
      Dex.totalRewardsOff true true :=
  payoutSplDyn2022Iff_of_exitStep IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true true claimReward_exitStep_dyn2022

end Percolator.Audit
