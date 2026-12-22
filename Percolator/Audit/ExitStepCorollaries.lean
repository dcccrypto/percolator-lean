import Percolator.Audit.ExitStepProofs

/-!
# Percolator.Audit.ExitStepCorollaries

Liveness (`ExitStepIff.toStage`), ledger (`ExitStepIff.ledgerVC`, `ExitStepIff.ledgerEqVC`,
`ExitStepIff.solventVC`) and `ChainTrace` solvency adapters (`ExitStepIff.solvent_targetStep`,
`ExitStepIff.preserves_chainTrace_step`) of any `ExitStepIff` instance.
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

/-! ### 4. Generic Liveness (`ExitStepIff.toStage`) & Ledger (`ExitStepIff.ledgerVC`) Corollaries -/

/-- **Liveness Corollary (`ExitStepIff.toStage`)**:
    Lifts ANY `ExitStepIff P op roles Pre Enabled eff Eff` instance directly into a 1-step
    `DslLiveness.LivenessStage` over `DslChainStep pid P.entrypoint P.cpiHandler ...`,
    composable via `composeLiveness` and `delayedExitLiveness`. -/
theorem ExitStepIff.toStage {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} {Pre Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {eff : Option (SplEffectSpec n)} {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hStep : ExitStepIff P op roles Pre Enabled eff Eff)
    {pid : Pubkey} {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {Start Post : Chain → Prop} {Rel : Chain → Chain → Prop}
    (metas : Chain → List TxAccMeta) (signers : Chain → List Pubkey) (ix : Chain → ByteArray)
    (hSign : ∀ c, Start c → ∀ k ∈ signers c, allowedSigners k ∧ ¬ isOffCurve k)
    (hSetup : ∀ c, Start c →
      ∃ (S : PrefixWithDup n roles c (metas c) (signers c) (ix c) pid),
        0 < (ix c).size ∧ byteArrayRead (ix c) 0 = op ∧
        let x := Query.inputs c (metas c) (signers c) (ix c) pid (resolvedSlotIdx roles (metas c) S.lenLe)
        let s : Scope := ⟨pid, metas c, signers c⟩
        Pre x s c ∧ Enabled x s c ∧ SplPre eff x c)
    (hPostRel : ∀ c (S : PrefixWithDup n roles c (metas c) (signers c) (ix c) pid) c', Start c →
      let x := Query.inputs c (metas c) (signers c) (ix c) pid (resolvedSlotIdx roles (metas c) S.lenLe)
      c'.accts = Eff x ⟨pid, metas c, signers c⟩ c →
      (∃ sPost, P.exec c pid (metas c) (signers c) (ix c) = .ok () sPost ∧
        c' = commitTx c (metas c) (signers c) sPost) → Post c' ∧ Rel c c') :
    LivenessStage
      (DslChainStep pid P.entrypoint P.cpiHandler isOffCurve isProgPda allowedSigners) Start Post Rel :=
  dslStep metas signers ix fun c hStart => by
    obtain ⟨S, hPos, hOp, hPre, hEn, hSpl⟩ := hSetup c hStart
    have hIff := hStep.1 c pid (metas c) (signers c) (ix c) S hPos hOp hPre
    have hOk : P.ok c pid (metas c) (signers c) (ix c) = true := hIff.1.mpr ⟨hEn, hSpl⟩
    have hAccts := hIff.2.2.2 ⟨hEn, hSpl⟩
    cases hEx : P.exec c pid (metas c) (signers c) (ix c) with
    | err e t => simp [ProgramDispatch.ok, hEx, Contract.succeeded] at hOk
    | ok u sPost =>
      cases u
      have hRunC : commitTx c (metas c) (signers c) sPost = P.run c pid (metas c) (signers c) (ix c) := by
        simp [ProgramDispatch.run, hEx, commitStep]
      have hPR := hPostRel c S (commitTx c (metas c) (signers c) sPost) hStart (hRunC ▸ hAccts) ⟨sPost, hEx, rfl⟩
      have hExSp : P.entrypoint ACC_MEM_LO { serializeTxWithCpi c (metas c) (signers c) (ix c) pid
          P.cpiHandler with stackSp := STACK_MEM_HI } = .ok () sPost := by
        rwa [serializeTxWithCpi_stackSp]
      exact ⟨hSign c hStart, sPost, hExSp, hPR.1, hPR.2⟩

/-- **Ledger VC Corollary (`ExitStepIff.ledgerVC`)**:
    Discharges `L.total (P.run ...).accts ≤ B'` directly from `ExitStepIff`
    (via `LedgerSpec.solvency_step_of_local_delta`), covering enabled and failing/aliased txs. -/
theorem ExitStepIff.ledgerVC {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} {Pre Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {eff : Option (SplEffectSpec n)}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hStep : ExitStepIff P op roles Pre Enabled eff Eff) (L : LedgerSpec) (fp : List Pubkey)
    {B B' : Nat} {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSolv : L.total c.accts ≤ B) (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = op)
    (hPreOrFail : (∃ (S : PrefixWithDup n roles c ms sg ix pid),
        let x := Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)
        let s : Scope := ⟨pid, ms, sg⟩
        Pre x s c ∧ (Enabled x s c → SplPre eff x c →
          (∀ k ∈ L.keys, k ∉ fp → L.contrib k (Eff x s c k) = L.contrib k (c.accts k)) ∧
          L.localSum fp (Eff x s c) + B ≤ L.localSum fp c.accts + B')) ∨
      DupViolates roles ms) (hLeB : B ≤ B') : L.total (P.run c pid ms sg ix).accts ≤ B' := by
  rcases hPreOrFail with ⟨S, hPre, hDelta⟩ | hDup
  · have hIff := hStep.1 c pid ms sg ix S hPos hOp hPre
    by_cases hCond : Enabled (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) ⟨pid, ms, sg⟩ c ∧
        SplPre eff (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) c
    · obtain ⟨hFr, hLoc⟩ := hDelta hCond.1 hCond.2
      have hAccts := hIff.2.2.2 hCond
      exact L.solvency_step_of_local_delta (fp := fp)
        (fun k hk hNot => hAccts ▸ hFr k hk hNot) hSolv (hAccts ▸ hLoc)
    · rw [hIff.2.2.1 hCond]
      exact Nat.le_trans hSolv hLeB
  · rw [(hStep.2.1 c pid ms sg ix hB hPos hOp hDup).2]
    exact Nat.le_trans hSolv hLeB

/-- **Exact Ledger Conservation Corollary (`ExitStepIff.ledgerEqVC`)**:
    Discharges `L.total (P.run ...).accts = L.total c.accts` directly from `ExitStepIff`
    (via `LedgerSpec.delta_preserves_ledger`). -/
theorem ExitStepIff.ledgerEqVC {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} {Pre Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {eff : Option (SplEffectSpec n)} {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hStep : ExitStepIff P op roles Pre Enabled eff Eff)
    (L : LedgerSpec) (fp : List Pubkey)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hPreOrFail : (∃ (S : PrefixWithDup n roles c ms sg ix pid),
        let idx := resolvedSlotIdx roles ms S.lenLe
        let x := Query.inputs c ms sg ix pid idx
        let s : Scope := ⟨pid, ms, sg⟩
        Pre x s c ∧
        (Enabled x s c → SplPre eff x c →
          (∀ k ∈ L.keys, k ∉ fp → L.contrib k (Eff x s c k) = L.contrib k (c.accts k)) ∧
          L.localSum fp (Eff x s c) = L.localSum fp c.accts)) ∨
      DupViolates roles ms) : L.total (P.run c pid ms sg ix).accts = L.total c.accts := by
  rcases hPreOrFail with ⟨S, hPre, hDelta⟩ | hDup
  · have hIff := hStep.1 c pid ms sg ix S hPos hOp hPre
    by_cases hCond : Enabled (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) ⟨pid, ms, sg⟩ c ∧
        SplPre eff (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) c
    · obtain ⟨hFr, hLoc⟩ := hDelta hCond.1 hCond.2
      have hAccts := hIff.2.2.2 hCond
      exact L.delta_preserves_ledger (fp := fp) (fun k hk hNot => hAccts ▸ hFr k hk hNot) (hAccts ▸ hLoc)
    · rw [hIff.2.2.1 hCond]
  · rw [(hStep.2.1 c pid ms sg ix hB hPos hOp hDup).2]

/-- **Solvency Preservation Corollary (`ExitStepIff.solventVC`)**:
    Discharges `L.Solvent vaultKey (P.run c pid ms sg ix).accts` directly from `ExitStepIff`
    for `L : LedgerSpec` (covers both enabled deposits/withdrawals and rejected/aliased txs). -/
theorem ExitStepIff.solventVC {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} {Pre Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {eff : Option (SplEffectSpec n)}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hStep : ExitStepIff P op roles Pre Enabled eff Eff) (L : LedgerSpec) (vaultKey : Pubkey)
    (fp : List Pubkey) {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hSolv : L.Solvent vaultKey c.accts) (hB : AgaveTxBounds c ms sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hPreOrFail : (∃ (S : PrefixWithDup n roles c ms sg ix pid),
        let idx := resolvedSlotIdx roles ms S.lenLe
        let x := Query.inputs c ms sg ix pid idx
        let s : Scope := ⟨pid, ms, sg⟩
        Pre x s c ∧ (Enabled x s c → SplPre eff x c →
          (∀ k ∈ L.keys, k ∉ fp → L.contrib k (Eff x s c k) = L.contrib k (c.accts k)) ∧
          L.localSum fp (Eff x s c) + vaultSplBalance c.accts vaultKey ≤
            L.localSum fp c.accts + vaultSplBalance (Eff x s c) vaultKey)) ∨
      DupViolates roles ms) : L.Solvent vaultKey (P.run c pid ms sg ix).accts := by
  rcases hPreOrFail with ⟨S, hPre, hDelta⟩ | hDup
  · have hIff := hStep.1 c pid ms sg ix S hPos hOp hPre
    by_cases hCond : Enabled (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) ⟨pid, ms, sg⟩ c ∧
        SplPre eff (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) c
    · obtain ⟨hFr, hLoc⟩ := hDelta hCond.1 hCond.2
      have hAccts := hIff.2.2.2 hCond
      change L.total (P.run c pid ms sg ix).accts ≤ vaultSplBalance (P.run c pid ms sg ix).accts vaultKey
      rw [hAccts]
      exact L.solvency_step_of_local_delta (fun k hk hNot => hFr k hk hNot) hSolv hLoc
    · unfold LedgerSpec.Solvent
      rw [hIff.2.2.1 hCond]
      exact hSolv
  · unfold LedgerSpec.Solvent
    rw [(hStep.2.1 c pid ms sg ix hB hPos hOp hDup).2]
    exact hSolv

/-- **Trace-Step Solvency Adapter (`ExitStepIff.solvent_targetStep`)**:
    Bridges `ExitStepIff` + `ExitStepIff.solventVC` into a single `op`-routed `targetTx` step
    compatible with `LeanSVM.Verify.World.chainTrace_preserves`: rules out `DupViolates` from
    `P.entrypoint ... = .ok () sPost` and supplies `S`, `Enabled`, `SplPre`, and `Eff`. -/
theorem ExitStepIff.solvent_targetStep {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} {Pre Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {eff : Option (SplEffectSpec n)}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hStep : ExitStepIff P op roles Pre Enabled eff Eff) (hwf : DupRole.WellFormed roles)
    (hCpi : P.cpiHandler = defaultCpiHandler) (L : LedgerSpec) (vaultKey : Pubkey)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hSolv : L.Solvent vaultKey c.accts) (hB : AgaveTxBounds c ms sg ix)
    (hLen : n ≤ ms.length) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hOk : P.entrypoint ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost)
    (hPreAndDelta : ∀ (S : PrefixWithDup n roles c ms sg ix pid),
      let x := Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)
      let s : Scope := ⟨pid, ms, sg⟩
      Pre x s c ∧ (Enabled x s c → SplPre eff x c → ∃ fp : List Pubkey,
        (∀ k ∈ L.keys, k ∉ fp → L.contrib k (Eff x s c k) = L.contrib k (c.accts k)) ∧
        L.localSum fp (Eff x s c) + vaultSplBalance c.accts vaultKey ≤
          L.localSum fp c.accts + vaultSplBalance (Eff x s c) vaultKey)) :
    L.Solvent vaultKey (commitTx c ms sg sPost).accts ∧
    (∃ (S : PrefixWithDup n roles c ms sg ix pid),
      let x := Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)
      Enabled x ⟨pid, ms, sg⟩ c ∧ SplPre eff x c ∧ (commitTx c ms sg sPost).accts = Eff x ⟨pid, ms, sg⟩ c) := by
  have hExec : P.exec c pid ms sg ix = .ok () sPost := by
    simpa [ProgramDispatch.exec, hCpi, serializeTxWithCpi_default] using hOk
  have hPok : P.ok c pid ms sg ix = true := by simp [ProgramDispatch.ok, hExec, Contract.succeeded]
  have hRunEq : P.run c pid ms sg ix = commitTx c ms sg sPost := by simp [ProgramDispatch.run, hExec, commitStep]
  have hAcc : RolesAccept roles ms hLen := by
    rcases rolesAccept_or_dupViolates hwf hLen with hA | hDup
    · exact hA
    · exact absurd ((hStep.2.1 c pid ms sg ix hB hPos hOp hDup).1 ▸ hPok) (by decide)
  let S : PrefixWithDup n roles c ms sg ix pid := ⟨hB, hLen, hAcc⟩
  obtain ⟨hPre, hDelta⟩ := hPreAndDelta S
  have hIff := hStep.1 c pid ms sg ix S hPos hOp hPre
  have hCond := hIff.1.mp hPok
  obtain ⟨fp, hFr, hLoc⟩ := hDelta hCond.1 hCond.2
  have hSolv' : L.Solvent vaultKey (commitTx c ms sg sPost).accts := by
    rw [← hRunEq]
    exact hStep.solventVC L vaultKey fp hSolv hB hPos hOp (Or.inl ⟨S, hPre, fun _ _ => ⟨hFr, hLoc⟩⟩)
  exact ⟨hSolv', S, hCond.1, hCond.2, hRunEq ▸ hIff.2.2.2 hCond⟩

/-- **Multi-Tx ChainTrace Adapter (`ExitStepIff.preserves_chainTrace_step`)**:
    Bridges `ExitStepIff` + `ExitStepIff.solventVC` into `LeanSVM.Verify.World.chainTrace_preserves`
    for `fun c => L.Solvent vaultKey c.accts ∧ RestInv c`. Discharges `op`-routed solvency via
    `ExitStepIff.solvent_targetStep`, leaving remaining `op`, non-`op`, tick, and external steps. -/
theorem ExitStepIff.preserves_chainTrace_step {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} {Pre Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {eff : Option (SplEffectSpec n)}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hStep : ExitStepIff P op roles Pre Enabled eff Eff) (hwf : DupRole.WellFormed roles)
    (hCpi : P.cpiHandler = defaultCpiHandler) {pid : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} (L : LedgerSpec) (vaultKey : Pubkey)
    (RestInv : Chain → Prop)
    (hOpTarget : ∀ c ms sg ix sPost, L.Solvent vaultKey c.accts → RestInv c →
      (∀ k ∈ sg, allowedSigners k ∧ ¬ isOffCurve k) → 0 < ix.size → byteArrayRead ix 0 = op →
      P.entrypoint ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost →
      AgaveTxBounds c ms sg ix ∧ n ≤ ms.length ∧
      (∀ (S : PrefixWithDup n roles c ms sg ix pid),
        let x := Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)
        let s : Scope := ⟨pid, ms, sg⟩
        Pre x s c ∧ (Enabled x s c → SplPre eff x c →
          (∃ fp : List Pubkey,
            (∀ k ∈ L.keys, k ∉ fp → L.contrib k (Eff x s c k) = L.contrib k (c.accts k)) ∧
            L.localSum fp (Eff x s c) + vaultSplBalance c.accts vaultKey ≤
              L.localSum fp c.accts + vaultSplBalance (Eff x s c) vaultKey) ∧
          RestInv (commitTx c ms sg sPost))))
    (hOtherTarget : ∀ c ms sg ix sPost, L.Solvent vaultKey c.accts → RestInv c →
      (∀ k ∈ sg, allowedSigners k ∧ ¬ isOffCurve k) → (ix.size = 0 ∨ byteArrayRead ix 0 ≠ op) →
      P.entrypoint ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost →
      L.Solvent vaultKey (commitTx c ms sg sPost).accts ∧ RestInv (commitTx c ms sg sPost))
    (hTick : ∀ c c', (L.Solvent vaultKey c.accts ∧ RestInv c) → c.slot.toNat ≤ c'.slot.toNat →
      c'.accts = c.accts → L.Solvent vaultKey c'.accts ∧ RestInv c')
    (hExt : ExternalChainPreserves pid isOffCurve isProgPda allowedSigners
      (fun c => L.Solvent vaultKey c.accts ∧ RestInv c)) {c0 cN : Chain}
    (hTr : ChainTrace pid P.entrypoint isOffCurve isProgPda allowedSigners c0 cN)
    (hInit : L.Solvent vaultKey c0.accts ∧ RestInv c0) :
    L.Solvent vaultKey cN.accts ∧ RestInv cN := by
  refine chainTrace_preserves ?_ hTick hExt hTr hInit
  intro c ms sg ix sPost ⟨hSolv, hRest⟩ hSign hOk
  by_cases hPos : 0 < ix.size
  · by_cases hOp : byteArrayRead ix 0 = op
    · obtain ⟨hB, hLen, hPreAndDelta⟩ := hOpTarget c ms sg ix sPost hSolv hRest hSign hPos hOp hOk
      obtain ⟨hSolv', S, hEn, hSpl, _⟩ := hStep.solvent_targetStep hwf hCpi L vaultKey hSolv hB hLen
        hPos hOp hOk fun S => ⟨(hPreAndDelta S).1, fun h1 h2 => ((hPreAndDelta S).2 h1 h2).1⟩
      exact ⟨hSolv', ((hPreAndDelta S).2 hEn hSpl).2⟩
    · exact hOtherTarget c ms sg ix sPost hSolv hRest hSign (Or.inr hOp) hOk
  · exact hOtherTarget c ms sg ix sPost hSolv hRest hSign (Or.inl (by omega)) hOk

end Percolator.Audit
