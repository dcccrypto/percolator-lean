import Percolator.Audit.ExitStepShort

/-!
# Percolator.Audit.ExitStepProofs

Generic handler-level soundness proofs (`exitStep_iff*`) for `Percolator.Audit.ExitStep`. The
liveness, ledger and `ChainTrace` corollaries are in `Percolator.Audit.ExitStepCorollaries`.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiEffectExt
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplSelfAuth
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.DslLedger
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward

/-! ### 3. Generic Handler-Level Theorems (`exitStep_iff_*`) -/

theorem serializeTxWithCpi_stackSp (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) :
    { serializeTxWithCpi c ms sg ix pid hCpi with stackSp := STACK_MEM_HI } =
      serializeTxWithCpi c ms sg ix pid hCpi := by
  unfold serializeTxWithCpi
  have h := (serializeTx_resets_runtime c ms sg ix pid).1
  cases hs : serializeTx c ms sg ix pid
  rw [hs] at h
  dsimp only at h
  subst h
  rfl

private theorem serializeTxWithCpi_mem_eq (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) :
    (serializeTxWithCpi c ms sg ix pid hCpi).mem = (serializeTx c ms sg ix pid).mem := rfl

private theorem exec_err_outcome {P : ProgramDispatch} {c : Chain} {pid : Pubkey}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {e : UInt64} {t : SvmState}
    (hErr : P.exec c pid ms sg ix = .err e t) :
    P.ok c pid ms sg ix = false ∧ (P.run c pid ms sg ix).accts = c.accts := by
  simp [ProgramDispatch.ok, ProgramDispatch.run, hErr, Contract.succeeded, commitStep]

private theorem splModelPred_iff_eval_splPre {n : Nat} {len : UInt64} {α β : Type}
    (flavor : TokenFlavor) (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (spl : SplTransferCall (Fin n) α β) (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (idx : Fin n → Fin ms.length) (pda : Pubkey → Pubkey → Prop) :
    let x := Query.inputs c ms sg ix pid idx
    SplModelPred h.toCpiHandler spl x c.slot ⟨pid, ms, sg⟩ pda ↔
      (h.eval x c.slot).isOk = true ∧
        SplPre (some (SplEffectSpec.ofCall flavor h spl pda)) x c := by
  intro x
  constructor
  · rintro ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAuth, hLe, hNoOv⟩
    have hEv' : h.eval x c.slot = .ok (v, res, fs₁, fs₂) := hEv
    have hIsOk : (h.eval x c.slot).isOk = true := by simp [hEv', Except.isOk, Except.toBool]
    have hAmt : effAmountOfEval h spl x c.slot = spl.amount v res := by
      simp [effAmountOfEval, hEv']
    refine ⟨hIsOk, ?_⟩
    dsimp only [SplPre, SplEffectSpec.ofCall]
    rw [hAmt]
    have hSig : x.signer spl.authAcct = true ∨ pda x.pid (x.key spl.authAcct) :=
      hAuth.elim (fun hMem => Or.inl (decide_eq_true (by simpa [x, Query.inputs] using hMem))) Or.inr
    exact ⟨hWrS, hWrD, hSig, hLe, hNoOv⟩
  · rintro ⟨hIsOk, hWrS, hWrD, hAuth, hLe, hNoOv⟩
    cases hEv : h.eval x c.slot with
    | error e => simp [hEv, Except.isOk, Except.toBool] at hIsOk
    | ok tup =>
      rcases tup with ⟨v, res, fs₁, fs₂⟩
      have hAmt : effAmountOfEval h spl x c.slot = spl.amount v res := by
        simp [effAmountOfEval, hEv]
      dsimp only [SplEffectSpec.ofCall] at hWrS hWrD hAuth hLe hNoOv
      rw [hAmt] at hLe hNoOv
      have hAuth' : x.key spl.authAcct ∈ sg ∨ pda pid (x.key spl.authAcct) :=
        hAuth.elim (fun hSig => Or.inl (by
          have : decide ((Query.inputs c ms sg ix pid idx).key spl.authAcct ∈ sg) = true := hSig
          exact decide_eq_true_eq.mp this)) Or.inr
      exact ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAuth', hLe, hNoOv⟩

private theorem spl_auth_minStack_le {n : Nat} {α : Type} (a : SplAuthKind (Fin n) α) :
    a.minStack + 1 ≤ STACK_MEM_HI.toNat := by
  cases a with
  | signer _ =>
    simp [SplAuthKind.minStack]
    decide
  | pda _ _ _ _ =>
    simp [SplAuthKind.minStack]
    decide

/-- **Non-CPI `VerifiedHandlerN` Handler-Level Theorem (`exitStep_iff_nonCpi`)**:
    For any `k`-target `VerifiedHandlerN k (Fin n) len α β` routed via `parsePrefixStrict n`
    under `defaultCpiHandler`, proves `ExitStepIff` with `roles = all .distinct`, `eff = none`,
    `Enabled x c := (h.toUpdateN.eval x c.slot).isOk = true`, and
    `Eff x s c := (h.model x c.slot).commit s c` —
    including exact alias rejection via `parsePrefixStrict_reject_alias`. -/
theorem exitStep_iff_nonCpi {k n : Nat} {len : UInt64} {α β : Type}
    (P : ProgramDispatch) (op : UInt8) (dupErr : UInt64)
    (h : VerifiedHandlerN k (Fin n) len α β)
    (safe : h.toUpdateN.Safe) (bound : h.toUpdateN.Bounded)
    (hNoCpi : P.cpiHandler = defaultCpiHandler) (hn : n < 2 ^ 64)
    (hRoute : ∀ c pid ms sg ix,
      AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
      P.exec c pid ms sg ix =
        h.entry (pure c.slot) dupErr ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid P.cpiHandler)) :
    ExitStepIff P op (fun _ : Fin n => .distinct)
      (fun _ _ _ => True)
      (fun x _ c => (h.toUpdateN.eval x c.slot).isOk = true)
      none
      (fun x s c => (h.model x c.slot).commit s c) := by
  refine ⟨?_, ?_, fun c pid ms sg ix hB hPos hOp short => ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s _
    have hS : StrictInput.Prefix n c ms sg ix pid := S.toStrict
    have hVer := h.verify_prefix safe bound hS dupErr STACK_MEM_HI c.slot S.lenLe (fwd_pure _ c.slot)
    have hIdxEq : idx = prefixIndex n S.lenLe := rfl
    have hExecEq : P.exec c pid ms sg ix =
        h.entry (pure c.slot) dupErr ACC_MEM_LO { hS.slots.sPre with stackSp := STACK_MEM_HI } := by
      have hSer : serializeTx c ms sg ix pid = { hS.slots.sPre with stackSp := STACK_MEM_HI } := by
        dsimp only [StrictInput.Prefix.slots, canonical]
        exact (serializeTxWithCpi_stackSp c ms sg ix pid defaultCpiHandler).symm.trans
          (serializeTxWithCpi_default c ms sg ix pid)
      rw [hRoute c pid ms sg ix S.bounds hPos hOp, hNoCpi, serializeTxWithCpi_default, hSer]
    have hOut := outcome_of_validates hVer.1
    have hEnIff : (h.model x c.slot).Enabled (fun _ _ => False) s c.acctOrEmpty ↔
        (h.toUpdateN.eval x c.slot).isOk = true := by
      have h1 := h.toUpdateN.enabled (c := c) (sg := sg) (ix := ix) (pid := pid) safe idx c.slot
      dsimp only [x, s, VerifiedHandlerN.model, idx, resolvedSlotIdx_distinct_eq] at h1 ⊢
      rw [h1]
      cases h.toUpdateN.eval (Query.inputs c ms sg ix pid (prefixIndex n S.lenLe)) c.slot with
      | error e => simp [Except.isOk, Except.toBool]
      | ok fs => simp [Except.isOk, Except.toBool]
    have hEx : Exact (h.model x c.slot) ((h.toUpdateN.eval x c.slot).isOk = true)
        (fun _ _ => False) s c.acctOrEmpty := hEnIff
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := Exact.outcome_iff hEx hOut
    have hProgOk : P.ok c pid ms sg ix =
        Contract.succeeded (h.entry (pure c.slot) dupErr ACC_MEM_LO
          { hS.slots.sPre with stackSp := STACK_MEM_HI }) := by
      simp [ProgramDispatch.ok, hExecEq]
    have hRunEq : (P.run c pid ms sg ix).accts =
        (commitStep c s (h.entry (pure c.slot) dupErr ACC_MEM_LO
          { hS.slots.sPre with stackSp := STACK_MEM_HI })).accts := by
      simp [ProgramDispatch.run, hExecEq, s]
    rw [hProgOk, hRunEq]
    simpa only [SplPre, and_true, hIdxEq] using ⟨hOk, hErr, hRoll, hCom⟩
  · intro c pid ms sg ix hB hPos hOp hDup
    obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
    have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
    have hvCpi : ValidSerializedInput (serializeTxWithCpi c ms sg ix pid P.cpiHandler)
        ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
      ValidSerializedInput.of_mem_eq (serializeTxWithCpi_mem_eq c ms sg ix pid P.cpiHandler) hv
    have hAlias := parsePrefixStrict_reject_alias n dupErr hvCpi hAl hLen
    have hErr : P.exec c pid ms sg ix =
        .err dupErr (serializeTxWithCpi c ms sg ix pid P.cpiHandler) := by
      rw [hRoute c pid ms sg ix hB hPos hOp]
      exact StrictInput.bind_error hAlias
    exact exec_err_outcome hErr
  · have mem := serializeTxWithCpi_mem_eq c ms sg ix pid P.cpiHandler
    obtain ⟨e, t, hErr⟩ := err_of_bind_parse (f := fun cur =>
        h.run (pure c.slot) cur) (parsePrefixStrict_short hB short hn dupErr mem)
    exact exec_err_outcome ((hRoute c pid ms sg ix hB hPos hOp).trans hErr)

/-- **Self-Authority Classic SPL v1 Handler-Level Theorem (`exitStep_iff_spl_selfAuth`)**:
    Covers `VerifiedCpiEffectHandler` with `h.effect = .splTransfer spl` and `spl.authAcct = spl.src`,
    natively supporting repeated `[vault, mint, dst, vault]` CPI accounts and arbitrary
    `DupRole.WellFormed roles` (including `parsePrefixStrict` when `roles = all .distinct`). -/
theorem exitStep_iff_spl_selfAuth {n : Nat} {len : UInt64} {α β : Type}
    (P : ProgramDispatch) (op : UInt8) (roles : Fin n → DupRole)
    (hwf : DupRole.WellFormed roles)
    (h : VerifiedCpiEffectHandler (Fin n) len α β) (spl : SplTransferCall (Fin n) α β)
    (hAuthSelf : spl.authAcct = spl.src) (hEff : h.effect = .splTransfer spl)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (pda : Pubkey → Pubkey → Prop)
    (hHand : P.cpiHandler = defaultCpiHandler ∨ P.cpiHandler = token2022CpiHandler)
    (hPinnedDist : ∀ {c ms sg ix pid} (S : PrefixWithDup n roles c ms sg ix pid),
      SplPinnedDistinct (resolvedSlotIdx roles ms S.lenLe) h.first h.second
        [spl.src, spl.mint, spl.dst] [spl.src, spl.dst, spl.mint])
    (hRoute : ∀ c pid ms sg ix (S : PrefixWithDup n roles c ms sg ix pid),
      0 < ix.size → byteArrayRead ix 0 = op →
      P.exec c pid ms sg ix =
        h.toCpiUpdate2.run (pure c.slot) (Query.slotCursor S.slots (resolvedSlotIdx roles ms S.lenLe))
          (serializeTxWithCpi c ms sg ix pid P.cpiHandler))
    (hAliasReject : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
      0 < ix.size → byteArrayRead ix 0 = op → DupViolates roles ms →
      ∃ e t, P.exec c pid ms sg ix = .err e t)
    (hShortReject : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
      0 < ix.size → byteArrayRead ix 0 = op → ms.length < n →
      ∃ e t, P.exec c pid ms sg ix = .err e t) :
    ExitStepIff P op roles
      (fun x _ c =>
        (∀ a k, spl.auth.pdaPred x a x.pid k → pda x.pid k) ∧
        (match spl.auth with
          | .signer auth => ¬ pda x.pid (x.key auth)
          | .pda _ _ _ _ => True) ∧
        (∀ v res fs₁ fs₂, h.eval x c.slot = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth spl x v x.pid))
      (fun x _ c => (h.eval x c.slot).isOk = true)
      (some (SplEffectSpec.ofCall .classic h spl pda))
      (fun x s c => (h.model x c.slot c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_, fun c pid ms sg ix hB hPos hOp short => ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hSigNoPda, hChain⟩
    let st := serializeTxWithCpi c ms sg ix pid P.cpiHandler
    have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := resolvedSlotIdx_nonDup hwf S
    obtain ⟨hNeTargetIdx, hNodupIdx3, hClean⟩ := hPinnedDist S
    have hStMem : st.mem = S.slots.sPre.mem := rfl
    have hTime : TxExecState (fun _ => False) (pure c.slot) st c.slot st := fwd_pure st c.slot
    have hIff := verifiedCpiEffect_spl_selfAuth_iff h spl hAuthSelf hEff safe bound S.slots idx
      hStMem c.slot hTime (hRoute c pid ms sg ix S hPos hOp)
      hHand rfl rfl rfl (show (0 : Nat) ≤ MAX_TX_DATA_ALLOC.toNat by decide) rfl
      (show pubkeyToBytes splTokenProgId ∉ ([] : List (List UInt8)) by simp)
      (spl_auth_minStack_le spl.auth) (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat from Nat.le_refl _)
      hNd hNeTargetIdx hNodupIdx3
      (hClean spl.src (by simp)).1 (hClean spl.src (by simp)).2
      (hClean spl.dst (by simp)).1 (hClean spl.dst (by simp)).2
      (hClean spl.mint (by simp)).1 (hClean spl.mint (by simp)).2
      hPda (by cases hA : spl.auth with | pda _ _ _ _ => trivial | signer _ =>
        rw [hA] at hSigNoPda
        exact hSigNoPda)
      hChain
    have hPred := splModelPred_iff_eval_splPre .classic h spl c pid ms sg ix idx pda
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := hIff
    exact ⟨hOk.trans hPred, hErr.trans (not_congr hPred),
      fun hN => hRoll (mt hPred.mp hN), fun hP => hCom (hPred.mpr hP)⟩
  · intro c pid ms sg ix hB hPos hOp hDup
    obtain ⟨e, t, hErr⟩ := hAliasReject c pid ms sg ix hB hPos hOp hDup
    exact exec_err_outcome hErr
  · obtain ⟨e, t, hErr⟩ := hShortReject c pid ms sg ix hB hPos hOp short
    exact exec_err_outcome hErr

/-- **Self-Authority Dynamic SPL v1 / Token-2022 170B ATA Handler-Level Theorem
    (`exitStep_iff_splDyn_selfAuth`)**:
    Covers `VerifiedCpiEffectHandler` with `h.effect = .splTransfer2022 spl allowKyc` and
    `spl.authAcct = spl.src` under `token2022CpiHandler`, natively supporting repeated
    `[vault, mint, dst, vault]` CPI accounts and arbitrary `DupRole.WellFormed roles`. -/
theorem exitStep_iff_splDyn_selfAuth {n : Nat} {len : UInt64} {α β : Type}
    (P : ProgramDispatch) (op : UInt8) (roles : Fin n → DupRole)
    (hwf : DupRole.WellFormed roles) (allowKyc : Bool)
    (h : VerifiedCpiEffectHandler (Fin n) len α β) (spl : SplTransferCall (Fin n) α β)
    (hAuthSelf : spl.authAcct = spl.src) (hEff : h.effect = .splTransfer2022 spl allowKyc)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (pda : Pubkey → Pubkey → Prop)
    (hHand : P.cpiHandler = token2022CpiHandler)
    (hPinnedDist : ∀ {c ms sg ix pid} (S : PrefixWithDup n roles c ms sg ix pid),
      SplPinnedDistinct (resolvedSlotIdx roles ms S.lenLe) h.first h.second
        [spl.tokProg, spl.src, spl.mint, spl.dst] [spl.src, spl.dst, spl.mint])
    (hRoute : ∀ c pid ms sg ix (S : PrefixWithDup n roles c ms sg ix pid),
      0 < ix.size → byteArrayRead ix 0 = op →
      P.exec c pid ms sg ix =
        h.toCpiUpdate2.run (pure c.slot) (Query.slotCursor S.slots (resolvedSlotIdx roles ms S.lenLe))
          (serializeTxWithCpi c ms sg ix pid P.cpiHandler))
    (hAliasReject : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
      0 < ix.size → byteArrayRead ix 0 = op → DupViolates roles ms →
      ∃ e t, P.exec c pid ms sg ix = .err e t)
    (hShortReject : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
      0 < ix.size → byteArrayRead ix 0 = op → ms.length < n →
      ∃ e t, P.exec c pid ms sg ix = .err e t) :
    ExitStepIff P op roles
      (fun x _ c =>
        (∀ a k, spl.auth.pdaPred x a x.pid k → pda x.pid k) ∧
        (match spl.auth with
          | .signer auth => ¬ pda x.pid (x.key auth)
          | .pda _ _ _ _ => True) ∧
        (∀ v res fs₁ fs₂, h.eval x c.slot = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth spl allowKyc x v x.pid))
      (fun x _ c => (h.eval x c.slot).isOk = true)
      (some (SplEffectSpec.ofCall .token2022 h spl pda))
      (fun x s c => (h.model x c.slot c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_, fun c pid ms sg ix hB hPos hOp short => ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hSigNoPda, hChain⟩
    let st := serializeTxWithCpi c ms sg ix pid P.cpiHandler
    have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := resolvedSlotIdx_nonDup hwf S
    obtain ⟨hNeTargetIdx, hNodupIdx4, hClean⟩ := hPinnedDist S
    have hStMem : st.mem = S.slots.sPre.mem := rfl
    have hTime : TxExecState (fun _ => False) (pure c.slot) st c.slot st := fwd_pure st c.slot
    have hIff := verifiedCpiEffect_splDyn_selfAuth_iff h spl allowKyc hAuthSelf hEff safe bound
      S.slots idx hStMem c.slot hTime (hRoute c pid ms sg ix S hPos hOp)
      hHand rfl rfl rfl (show (0 : Nat) ≤ MAX_TX_DATA_ALLOC.toNat by decide) rfl
      (show pubkeyToBytes splTokenProgId ∉ ([] : List (List UInt8)) by simp)
      (show pubkeyToBytes splToken2022ProgId ∉ ([] : List (List UInt8)) by simp)
      (spl_auth_minStack_le spl.auth) (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat from Nat.le_refl _)
      hNd hNeTargetIdx hNodupIdx4
      (hClean spl.src (by simp)).1 (hClean spl.src (by simp)).2
      (hClean spl.dst (by simp)).1 (hClean spl.dst (by simp)).2
      (hClean spl.mint (by simp)).1 (hClean spl.mint (by simp)).2
      hPda (by cases hA : spl.auth with | pda _ _ _ _ => trivial | signer _ =>
        rw [hA] at hSigNoPda
        exact hSigNoPda)
      hChain
    have hPred := splModelPred_iff_eval_splPre .token2022 h spl c pid ms sg ix idx pda
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := hIff
    exact ⟨hOk.trans hPred, hErr.trans (not_congr hPred),
      fun hN => hRoll (mt hPred.mp hN), fun hP => hCom (hPred.mpr hP)⟩
  · intro c pid ms sg ix hB hPos hOp hDup
    obtain ⟨e, t, hErr⟩ := hAliasReject c pid ms sg ix hB hPos hOp hDup
    exact exec_err_outcome hErr
  · obtain ⟨e, t, hErr⟩ := hShortReject c pid ms sg ix hB hPos hOp short
    exact exec_err_outcome hErr

/-- **Clock-Guarded Self-Authority Dynamic SPL v1 / Token-2022 Handler-Level Theorem
    (`exitStep_iff_splClockDyn_selfAuth`)**:
    Covers `VerifiedCpiClockHandler` with `h.base.effect = .splTransfer2022 spl allowKyc` and
    `spl.authAcct = spl.src` under `token2022CpiHandler` (ready for Core Op 7). -/
theorem exitStep_iff_splClockDyn_selfAuth {n : Nat} {len : UInt64} {α β : Type}
    (P : ProgramDispatch) (op : UInt8) (roles : Fin n → DupRole)
    (hwf : DupRole.WellFormed roles) (allowKyc : Bool)
    (h : VerifiedCpiClockHandler (Fin n) len α β) (spl : SplTransferCall (Fin n) α β)
    (hAuthSelf : spl.authAcct = spl.src) (hEff : h.base.effect = .splTransfer2022 spl allowKyc)
    (safe : SafeDistinct h.base.toCpiUpdate2) (bound : h.Bounded)
    (pda : Pubkey → Pubkey → Prop)
    (hHand : P.cpiHandler = token2022CpiHandler)
    (hPinnedDist : ∀ {c ms sg ix pid} (S : PrefixWithDup n roles c ms sg ix pid),
      SplPinnedDistinct (resolvedSlotIdx roles ms S.lenLe) h.base.first h.base.second
        [spl.tokProg, spl.src, spl.mint, spl.dst] [spl.src, spl.dst, spl.mint])
    (hRoute : ∀ c pid ms sg ix (S : PrefixWithDup n roles c ms sg ix pid),
      0 < ix.size → byteArrayRead ix 0 = op →
      P.exec c pid ms sg ix =
        h.run (pure c.slot) (Query.slotCursor S.slots (resolvedSlotIdx roles ms S.lenLe))
          (serializeTxWithCpi c ms sg ix pid P.cpiHandler))
    (hAliasReject : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
      0 < ix.size → byteArrayRead ix 0 = op → DupViolates roles ms →
      ∃ e t, P.exec c pid ms sg ix = .err e t)
    (hShortReject : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
      0 < ix.size → byteArrayRead ix 0 = op → ms.length < n →
      ∃ e t, P.exec c pid ms sg ix = .err e t) :
    ExitStepIff P op roles
      (fun x _ c =>
        (∀ a k, spl.auth.pdaPred x a x.pid k → pda x.pid k) ∧
        (match spl.auth with
          | .signer auth => ¬ pda x.pid (x.key auth)
          | .pda _ _ _ _ => True) ∧
        (∀ v res fs₁ fs₂, h.base.eval x c.slot = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth spl allowKyc x v x.pid))
      (fun x _ c => (h.guard c.slot).eval x = .ok () ∧ (h.base.eval x c.slot).isOk = true)
      (some (SplEffectSpec.ofCall .token2022 h.base spl pda))
      (fun x s c => (h.model x c.slot c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_, fun c pid ms sg ix hB hPos hOp short => ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hSigNoPda, hChain⟩
    let st := serializeTxWithCpi c ms sg ix pid P.cpiHandler
    have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := resolvedSlotIdx_nonDup hwf S
    obtain ⟨hNeTargetIdx, hNodupIdx4, hClean⟩ := hPinnedDist S
    have hStMem : st.mem = S.slots.sPre.mem := rfl
    have hTime : TxExecState (fun _ => False) (pure c.slot) st c.slot st := fwd_pure st c.slot
    have hIff := verifiedCpiClock_splDyn_selfAuth_iff h spl allowKyc hAuthSelf hEff safe bound
      S.slots idx hStMem c.slot hTime (hRoute c pid ms sg ix S hPos hOp)
      hHand rfl rfl rfl (show (0 : Nat) ≤ MAX_TX_DATA_ALLOC.toNat by decide) rfl
      (show pubkeyToBytes splTokenProgId ∉ ([] : List (List UInt8)) by simp)
      (show pubkeyToBytes splToken2022ProgId ∉ ([] : List (List UInt8)) by simp)
      (spl_auth_minStack_le spl.auth) (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat from Nat.le_refl _)
      hNd hNeTargetIdx hNodupIdx4
      (hClean spl.src (by simp)).1 (hClean spl.src (by simp)).2
      (hClean spl.dst (by simp)).1 (hClean spl.dst (by simp)).2
      (hClean spl.mint (by simp)).1 (hClean spl.mint (by simp)).2
      hPda (by cases hA : spl.auth with | pda _ _ _ _ => trivial | signer _ =>
        rw [hA] at hSigNoPda
        exact hSigNoPda)
      hChain
    have hPred : SplClockModelPred h spl x c.slot s pda ↔
        ((h.guard c.slot).eval x = .ok () ∧ (h.base.eval x c.slot).isOk = true) ∧
          SplPre (some (SplEffectSpec.ofCall .token2022 h.base spl pda)) x c := by
      have hBase := splModelPred_iff_eval_splPre .token2022 h.base spl c pid ms sg ix idx pda
      simp only [SplClockModelPred]
      constructor
      · rintro ⟨hG, hM⟩
        obtain ⟨hEv, hPre⟩ := hBase.mp hM
        exact ⟨⟨hG, hEv⟩, hPre⟩
      · rintro ⟨⟨hG, hEv⟩, hPre⟩
        exact ⟨hG, hBase.mpr ⟨hEv, hPre⟩⟩
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := hIff
    exact ⟨hOk.trans hPred, hErr.trans (not_congr hPred),
      fun hN => hRoll (mt hPred.mp hN), fun hP => hCom (hPred.mpr hP)⟩
  · intro c pid ms sg ix hB hPos hOp hDup
    obtain ⟨e, t, hErr⟩ := hAliasReject c pid ms sg ix hB hPos hOp hDup
    exact exec_err_outcome hErr
  · obtain ⟨e, t, hErr⟩ := hShortReject c pid ms sg ix hB hPos hOp short
    exact exec_err_outcome hErr

/-- Concrete 6-slot mixed-role layout (`0..4` `.distinct`, `5 := .dupOf 0`): well-formed,
    satisfies `SplPinnedDistinct` for ALL `PrefixWithDup` transactions (despite `5` legitimately
    aliasing `0` and collapsing `resolvedSlotIdx ... 5 = resolvedSlotIdx ... 0`). -/
def mixedDupRoles6 (i : Fin 6) : DupRole :=
  if i.val = 5 then .dupOf 0 else .distinct

theorem mixedDupRoles6_witness :
    DupRole.WellFormed mixedDupRoles6 ∧
    (∀ {c ms sg ix pid} (S : PrefixWithDup 6 mixedDupRoles6 c ms sg ix pid),
      SplPinnedDistinct (resolvedSlotIdx mixedDupRoles6 ms S.lenLe) 0 1 [2, 3, 4] [2, 3, 4]) ∧
    (∀ {ms : List TxAccMeta} (hLen : 6 ≤ ms.length),
      (ms[5]'(Nat.lt_of_lt_of_le (by decide) hLen)).key =
        (ms[0]'(Nat.lt_of_lt_of_le (by decide) hLen)).key →
      resolvedSlotIdx mixedDupRoles6 ms hLen 5 =
        resolvedSlotIdx mixedDupRoles6 ms hLen 0) := by
  refine ⟨fun i => ?_, fun {c ms sg ix pid} S => ?_, fun {ms} hLen hEq => ?_⟩
  · by_cases h5 : i.val = 5
    · simp only [mixedDupRoles6, h5, ↓reduceIte]
      exact ⟨by omega, rfl⟩
    · simp only [mixedDupRoles6, h5, ↓reduceIte]
  · have hDist : ∀ a b : Fin 6, a ≠ b → a.val < 5 → b.val < 5 →
        resolvedSlotIdx mixedDupRoles6 ms S.lenLe a ≠
          resolvedSlotIdx mixedDupRoles6 ms S.lenLe b := fun a b hNe ha hb =>
      resolvedSlotIdx_ne_of_roles S.lenLe hNe
        (fun p h => by simp [mixedDupRoles6, Nat.ne_of_lt ha] at h)
        (fun p h => by simp [mixedDupRoles6, Nat.ne_of_lt hb] at h)
        (fun pa _ h => by simp [mixedDupRoles6, Nat.ne_of_lt ha] at h)
    refine ⟨hDist 0 1 (by decide) (by decide) (by decide), ?_, fun a ha => ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, and_true, not_or, not_false_eq_true]
      exact ⟨⟨hDist 2 3 (by decide) (by decide) (by decide),
              hDist 2 4 (by decide) (by decide) (by decide)⟩,
              hDist 3 4 (by decide) (by decide) (by decide)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨hDist 2 0 (by decide) (by decide) (by decide), hDist 2 1 (by decide) (by decide) (by decide)⟩
      · exact ⟨hDist 3 0 (by decide) (by decide) (by decide), hDist 3 1 (by decide) (by decide) (by decide)⟩
      · exact ⟨hDist 4 0 (by decide) (by decide) (by decide), hDist 4 1 (by decide) (by decide) (by decide)⟩
  · apply Fin.ext
    change (resolvedSlotIdx mixedDupRoles6 ms hLen ⟨5, by decide⟩).val =
      (resolvedSlotIdx mixedDupRoles6 ms hLen ⟨0, by decide⟩).val
    simp [resolvedSlotIdx, mixedDupRoles6, hEq]

/-- Strict-prefix (`roles = fun _ => .distinct`) `parsePrefixStrict` alias rejection helper for
    any `ProgramDispatch` routing via `parsePrefixStrict n`. -/
theorem alias_reject_of_parsePrefixStrict {n : Nat}
    (P : ProgramDispatch) (dupErr : UInt64)
    (cont : Query.Cursor (Fin n) → SolanaM Unit)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix)
    (hDup : DupViolates (fun _ : Fin n => .distinct) ms)
    (hMap : n ≤ ms.length →
      P.exec c pid ms sg ix =
        (parsePrefixStrict n ACC_MEM_LO dupErr >>= cont)
          (serializeTxWithCpi c ms sg ix pid P.cpiHandler)) :
    ∃ e t, P.exec c pid ms sg ix = .err e t := by
  obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hvCpi : ValidSerializedInput (serializeTxWithCpi c ms sg ix pid P.cpiHandler)
      ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    ValidSerializedInput.of_mem_eq (serializeTxWithCpi_mem_eq c ms sg ix pid P.cpiHandler) hv
  have hAlR := parsePrefixStrict_reject_alias n dupErr hvCpi hAl hLen
  refine ⟨dupErr, serializeTxWithCpi c ms sg ix pid P.cpiHandler, ?_⟩
  rw [hMap hLen]
  exact StrictInput.bind_error hAlR

/-- `parsePrefixWithDup` alias rejection helper for any `DupRole.WellFormed roles` when
    `DupViolates roles ms` holds (covers both `.distinct` duplicates and wrong-target `.dupOf`). -/
theorem not_ok_of_parsePrefixWithDup {n : Nat} {roles : Fin n → DupRole}
    (hn64 : n < 2 ^ 64) (hwf : DupRole.WellFormed roles) (dupErr : UInt64)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (hB : AgaveTxBounds c ms sg ix) (hDup : DupViolates roles ms)
    (s : SvmState) (hMem : s.mem = (serializeTx c ms sg ix pid).mem)
    {res : (Fin n → AccountView) × Ptr × UInt64 × IxData × Ptr} {s' : SvmState} :
    parsePrefixWithDup n roles ACC_MEM_LO dupErr s ≠ .ok res s' := by
  intro hOk
  obtain ⟨hLen, j, hIsDup, hRole⟩ := dupViolates_isDup (c := c) (sg := sg) hDup
  have hv := ValidSerializedInput.of_mem_eq hMem (serializeTx_valid_input_of_bounds c ms sg ix pid hB)
  rcases res with ⟨accs, trailStart, trailCnt, ixSl, pidPtr⟩
  obtain ⟨_, hk, hSlots, _, _, _, _, _⟩ := parsePrefixWithDup_ok hn64 hwf hv hOk
  have hSj := hSlots j
  have hjM : j.val < ms.length := Nat.lt_of_lt_of_le j.isLt hLen
  have hIsDup' : ((txAccSpecs c ms sg)[j.val]'(txAccSpecs_length c ms sg ▸ hjM)).isDup = true := hIsDup
  cases hrj : roles j with
  | distinct =>
    simp only [ResolvedSlotOk, hrj] at hSj
    exact absurd (hSj.2.symm.trans hIsDup') (by decide)
  | dupOf prev =>
    simp only [hrj] at hRole
    rcases hRole with ⟨hp, hKeyNe⟩
    have hpM : prev < ms.length := Nat.lt_of_lt_of_le (Nat.lt_trans hp j.isLt) hLen
    simp only [ResolvedSlotOk, hrj] at hSj
    rcases hSj with ⟨_, hNd⟩ | ⟨_, _, _, _, hDupIdx⟩
    · exact absurd (hNd.symm.trans hIsDup') (by decide)
    · have hEq := (txAccSpecs_dup_key_eq c ms sg hB.1 hjM hpM hIsDup' hDupIdx).2.1
      exact hKeyNe hEq.symm

/-- Bind-level rejection helper for `parsePrefixWithDup` under `DupViolates roles ms`. -/
theorem err_of_parsePrefixWithDup {n : Nat} {roles : Fin n → DupRole}
    (hn64 : n < 2 ^ 64) (hwf : DupRole.WellFormed roles) (dupErr : UInt64)
    (cont : (Fin n → AccountView) × Ptr × UInt64 × IxData × Ptr → SolanaM Unit)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (hB : AgaveTxBounds c ms sg ix) (hDup : DupViolates roles ms)
    (s : SvmState) (hMem : s.mem = (serializeTx c ms sg ix pid).mem) :
    ∃ e t, (parsePrefixWithDup n roles ACC_MEM_LO dupErr >>= cont) s = .err e t := by
  cases hP : parsePrefixWithDup n roles ACC_MEM_LO dupErr s with
  | ok res s' =>
    exact absurd hP (not_ok_of_parsePrefixWithDup hn64 hwf dupErr hB hDup s hMem)
  | err e t =>
    exact ⟨e, t, by simp [Bind.bind, SolanaM.bind, hP]⟩

/-- **One-Call Self-Authority SPL Handler Theorem (`exitStep_iff`)**:
    Unified dispatch over `TokenFlavor` (`classic` or `token2022`) for any `VerifiedCpiEffectHandler`
    with self-authority (`spl.authAcct = spl.src`) and `parsePrefixStrict n` routing. -/
theorem exitStep_iff {n : Nat} {len : UInt64} {α β : Type}
    (P : ProgramDispatch) (op : UInt8) (dupErr : UInt64) (flavor : TokenFlavor)
    (allowKyc : Bool) (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (spl : SplTransferCall (Fin n) α β) (hAuthSelf : spl.authAcct = spl.src)
    (hEff : match flavor with
      | .classic   => h.effect = .splTransfer spl
      | .token2022 => h.effect = .splTransfer2022 spl allowKyc)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (pda : Pubkey → Pubkey → Prop)
    (hHand : P.cpiHandler = flavor.handler) (hn : n < 2 ^ 64)
    (hNeTarget : h.first ≠ h.second)
    (hNodup4 : ([spl.tokProg, spl.src, spl.mint, spl.dst] : List (Fin n)).Nodup)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    (hCleanMint₁ : spl.mint ≠ h.first) (hCleanMint₂ : spl.mint ≠ h.second)
    (hRoute : ∀ c pid ms sg ix,
      AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
      P.exec c pid ms sg ix =
        h.entry (pure c.slot) dupErr ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid P.cpiHandler)) :
    ExitStepIff P op (fun _ : Fin n => .distinct)
      (fun x _ c =>
        (∀ a k, spl.auth.pdaPred x a x.pid k → pda x.pid k) ∧
        (match spl.auth with
          | .signer auth => ¬ pda x.pid (x.key auth)
          | .pda _ _ _ _ => True) ∧
        (∀ v res fs₁ fs₂, h.eval x c.slot = .ok (v, res, fs₁, fs₂) →
          match flavor with
          | .classic   => SplChainPreV1SelfAuth spl x v x.pid
          | .token2022 => SplChainPreDynSelfAuth spl allowKyc x v x.pid))
      (fun x _ c => (h.eval x c.slot).isOk = true)
      (some (SplEffectSpec.ofCall flavor h spl pda))
      (fun x s c => (h.model x c.slot c.acctOrEmpty).commit s c) := by
  have hDist : ∀ {c ms sg ix pid}
      (S : PrefixWithDup n (fun _ : Fin n => .distinct) c ms sg ix pid) (a b : Fin n),
      a ≠ b → resolvedSlotIdx (fun _ : Fin n => .distinct) ms S.lenLe a ≠
        resolvedSlotIdx (fun _ : Fin n => .distinct) ms S.lenLe b := by
    intro c ms sg ix pid S a b hNe hEq
    exact hNe (Fin.ext (by simpa [resolvedSlotIdx] using congrArg Fin.val hEq))
  have hPin3 : ∀ {c ms sg ix pid}
      (S : PrefixWithDup n (fun _ : Fin n => .distinct) c ms sg ix pid),
      SplPinnedDistinct (resolvedSlotIdx (fun _ : Fin n => .distinct) ms S.lenLe) h.first h.second
        [spl.src, spl.mint, spl.dst] [spl.src, spl.dst, spl.mint] := by
    intro c ms sg ix pid S
    have hN3 := (List.nodup_cons.mp hNodup4).2
    refine ⟨hDist S _ _ hNeTarget, ?_, fun a ha => ?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {a b} _ _ hNe => hDist S a b hNe) hN3)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨hDist S _ _ hCleanSrc₁, hDist S _ _ hCleanSrc₂⟩
      · exact ⟨hDist S _ _ hCleanDst₁, hDist S _ _ hCleanDst₂⟩
      · exact ⟨hDist S _ _ hCleanMint₁, hDist S _ _ hCleanMint₂⟩
  have hRunRoute : ∀ c pid ms sg ix
      (S : PrefixWithDup n (fun _ : Fin n => .distinct) c ms sg ix pid),
      0 < ix.size → byteArrayRead ix 0 = op →
      P.exec c pid ms sg ix =
        h.toCpiUpdate2.run (pure c.slot)
          (Query.slotCursor S.slots (resolvedSlotIdx (fun _ : Fin n => .distinct) ms S.lenLe))
          (serializeTxWithCpi c ms sg ix pid P.cpiHandler) := by
    intro c pid ms sg ix S hPos hOp
    rw [hRoute c pid ms sg ix S.bounds hPos hOp]
    dsimp only [VerifiedCpiEffectHandler.entry, VerifiedCpiEffectHandler.toCpiHandler,
      VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiHandler2.entry]
    have hNd : ∀ j : Fin n, S.slots.nonDup (prefixIndex n S.lenLe j) = true :=
      fun j => by simpa [resolvedSlotIdx_distinct_eq] using
        resolvedSlotIdx_nonDup (fun _ => trivial) S j
    have hParse := parsePrefixStrict_valid_mem n dupErr S.slots S.lenLe hNd
      (serializeTxWithCpi_mem_eq c ms sg ix pid P.cpiHandler)
    rw [CheckedDispatch.bind_ok hParse]
    rfl
  have hShort : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
      0 < ix.size → byteArrayRead ix 0 = op → ms.length < n →
      ∃ e t, P.exec c pid ms sg ix = .err e t := fun c pid ms sg ix hB hPos hOp short => by
    have mem := serializeTxWithCpi_mem_eq c ms sg ix pid P.cpiHandler
    obtain ⟨e, t, hErr⟩ := err_of_bind_parse (f := fun cur =>
        h.toCpiUpdate2.run (pure c.slot) cur) (parsePrefixStrict_short hB short hn dupErr mem)
    exact ⟨e, t, (hRoute c pid ms sg ix hB hPos hOp).trans hErr⟩
  cases flavor with
  | classic =>
    exact exitStep_iff_spl_selfAuth P op (fun _ => .distinct) (fun _ => trivial) h spl
      hAuthSelf hEff safe bound pda (Or.inl hHand) hPin3
      hRunRoute (fun c pid ms sg ix hB hPos hOp hDup =>
        alias_reject_of_parsePrefixStrict P dupErr
          (fun cur => h.toCpiUpdate2.run (pure c.slot) cur) hB hDup
          (fun _ => by
            simpa [VerifiedCpiEffectHandler.entry, VerifiedCpiEffectHandler.toCpiHandler,
              VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiHandler2.entry,
              VerifiedCpiHandler2.run] using hRoute c pid ms sg ix hB hPos hOp))
      hShort
  | token2022 =>
    have hPin4 : ∀ {c ms sg ix pid}
        (S : PrefixWithDup n (fun _ : Fin n => .distinct) c ms sg ix pid),
        SplPinnedDistinct (resolvedSlotIdx (fun _ : Fin n => .distinct) ms S.lenLe) h.first h.second
          [spl.tokProg, spl.src, spl.mint, spl.dst] [spl.src, spl.dst, spl.mint] := by
      intro c ms sg ix pid S
      refine ⟨hDist S _ _ hNeTarget, ?_, (hPin3 S).2.2⟩
      exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {a b} _ _ hNe => hDist S a b hNe) hNodup4)
    exact exitStep_iff_splDyn_selfAuth P op (fun _ => .distinct) (fun _ => trivial) allowKyc h spl
      hAuthSelf hEff safe bound pda hHand hPin4
      hRunRoute (fun c pid ms sg ix hB hPos hOp hDup =>
        alias_reject_of_parsePrefixStrict P dupErr
          (fun cur => h.toCpiUpdate2.run (pure c.slot) cur) hB hDup
          (fun _ => by
            simpa [VerifiedCpiEffectHandler.entry, VerifiedCpiEffectHandler.toCpiHandler,
              VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiHandler2.entry,
              VerifiedCpiHandler2.run] using hRoute c pid ms sg ix hB hPos hOp))
      hShort

end Percolator.Audit
