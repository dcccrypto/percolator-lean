import Percolator.Audit.ExitStepCorollaries
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.ProgramTrace

/-!
# Percolator.Audit.Program

`ProgramContract` (`percolator-lean#335`, B6 Half 1): what a companion program's audit provides once
over its real `ProgramDispatch`:
- `route` / `closed`: opcode routing table, and rejection of everything outside it,
- `step`: a per-op post-specification of every successful admissible transaction,
- a ledger invariant `Inv` with `Genesis`, per-op `ledgerVC`, clock and environment conditions, and
- an optional per-op `footprint` with its frame condition.

`outsideStep` is the `Env` of contracts whose invariant reads only the program's own accounts.

From these: `ProgramContract.trace`, `ProgramContract.frame` and `ProgramContract.liveness`.

`Adm` is the per-transaction side condition of a contract. Traces (`ProgramContract.Step`) range only
over admissible transactions, clock advances, and external steps allowed by `Env`.

`exitStep_iff_strictParse` turns any strict-prefix non-CPI handler into an `ExitStepIff`, and
`ProgramContract.exitStage` turns an `ExitStepIff` into a liveness stage of the contract.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslLiveness
open LeanSVM.Verify.ConstructiveChainAuto

/-! ### 1. `ExitStepIff` of a strict-prefix non-CPI handler -/

private theorem withCpi_mem (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (h : VerifyCpiHandler) :
    (serializeTxWithCpi c ms sg ix pid h).mem = (serializeTx c ms sg ix pid).mem := rfl

/-- A non-CPI handler of the shape `parsePrefixStrict n >>= run`, whose committed outcome on every
    strict prefix refines `model`, satisfies `ExitStepIff` with all roles distinct and no CPI effect. -/
theorem exitStep_iff_strictParse {n : Nat} (P : ProgramDispatch) (op : UInt8) (dupErr : UInt64)
    (run : Query.Cursor (Fin n) → SolanaM Unit)
    (model : Query.Inputs (Fin n) → Chain → Contract)
    (hn : n < 2 ^ 64)
    (hRoute : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
      P.exec c pid ms sg ix =
        (parsePrefixStrict n ACC_MEM_LO dupErr >>= run) (serializeTxWithCpi c ms sg ix pid P.cpiHandler))
    (hOut : ∀ c pid ms sg ix, StrictInput.Prefix n c ms sg ix pid → ∀ hLen : n ≤ ms.length,
      0 < ix.size → byteArrayRead ix 0 = op →
      (model (Query.inputs c ms sg ix pid (prefixIndex n hLen)) c).Outcome (fun _ _ => False)
        ⟨pid, ms, sg⟩ c (P.ok c pid ms sg ix) (P.run c pid ms sg ix).accts) :
    ExitStepIff P op (fun _ : Fin n => .distinct)
      (fun _ _ _ => True)
      (fun x s c => (model x c).Enabled (fun _ _ => False) s c.acctOrEmpty)
      none
      (fun x s c => (model x c).commit s c) := by
  have reject : ∀ c pid ms sg ix e t, P.exec c pid ms sg ix = .err e t →
      P.ok c pid ms sg ix = false ∧ (P.run c pid ms sg ix).accts = c.accts := by
    intro c pid ms sg ix e t h
    simp [ProgramDispatch.ok, ProgramDispatch.run, h, Contract.succeeded, commitStep]
  refine ⟨?_, ?_, fun c pid ms sg ix hB hPos hOp short => ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s _
    have h := hOut c pid ms sg ix S.toStrict S.lenLe hPos hOp
    have hEx : Exact (model x c)
        ((model x c).Enabled (fun _ _ => False) s c.acctOrEmpty)
        (fun _ _ => False) s c.acctOrEmpty := Iff.rfl
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := Exact.outcome_iff hEx h
    simpa only [SplPre, and_true] using ⟨hOk, hErr, hRoll, hCom⟩
  · intro c pid ms sg ix hB hPos hOp hDup
    obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
    have hv := ValidSerializedInput.of_mem_eq (withCpi_mem c ms sg ix pid P.cpiHandler)
      (serializeTx_valid_input_of_bounds c ms sg ix pid hB)
    have hAlias := parsePrefixStrict_reject_alias n dupErr hv hAl hLen
    exact reject c pid ms sg ix _ _ ((hRoute c pid ms sg ix hB hPos hOp).trans
      (StrictInput.bind_error hAlias))
  · have mem := withCpi_mem c ms sg ix pid P.cpiHandler
    obtain ⟨e, t, hErr⟩ := err_of_bind_parse (f := run) (parsePrefixStrict_short hB short hn dupErr mem)
    exact reject c pid ms sg ix e t ((hRoute c pid ms sg ix hB hPos hOp).trans hErr)

/-! ### Programs under the default CPI runtime -/

/-- A compiled entrypoint under the default CPI runtime. -/
def plainProgram (entry : Ptr → SolanaM Unit) : ProgramDispatch := { entrypoint := entry }

theorem plainProgram_exec (entry : Ptr → SolanaM Unit) (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :
    (plainProgram entry).exec c pid ms sg ix = entry ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  unfold ProgramDispatch.exec
  rw [show (plainProgram entry).cpiHandler = defaultCpiHandler from rfl, serializeTxWithCpi_default]
  rfl

theorem plainProgram_ok (entry : Ptr → SolanaM Unit) (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :
    (plainProgram entry).ok c pid ms sg ix =
      Contract.succeeded (entry ACC_MEM_LO (serializeTx c ms sg ix pid)) := by
  unfold ProgramDispatch.ok
  rw [plainProgram_exec]

theorem plainProgram_run (entry : Ptr → SolanaM Unit) (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :
    (plainProgram entry).run c pid ms sg ix = executeChainTxn c pid entry ms sg ix := by
  unfold ProgramDispatch.run executeChainTxn
  rw [plainProgram_exec]
  rfl

/-! ### 2. `ProgramContract` -/

/-- Everything a companion program's audit provides once, over its real dispatcher `P` deployed at
    `pid`. -/
structure ProgramContract (P : ProgramDispatch) (pid : Pubkey) where
  /-- Assigned opcodes. -/
  ops : List UInt8
  /-- Routing table: the handler run for each assigned opcode. -/
  handler : UInt8 → Ptr → SolanaM Unit
  /-- The entrypoint runs exactly the routed handler. -/
  route : ∀ op ∈ ops, ∀ c ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
    P.exec c pid ms sg ix = handler op ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid P.cpiHandler)
  /-- Per-transaction side condition under which the contract speaks. -/
  Adm : Chain → List TxAccMeta → List Pubkey → ByteArray → Prop
  /-- Empty data and unassigned opcodes are rejected. -/
  closed : ∀ c ms sg ix, Adm c ms sg ix → (ix.size = 0 ∨ byteArrayRead ix 0 ∉ ops) →
    P.ok c pid ms sg ix = false
  /-- Per-op post-specification of the committed accounts. -/
  Post : UInt8 → Chain → List TxAccMeta → List Pubkey → ByteArray →
    (Pubkey → Option ChainAcct) → Prop
  /-- Every successful admissible transaction meets its op's post-specification. -/
  step : ∀ op ∈ ops, ∀ c ms sg ix, Adm c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
    P.ok c pid ms sg ix = true → Post op c ms sg ix (P.run c pid ms sg ix).accts
  /-- Ledger invariant. -/
  Inv : Chain → Prop
  /-- Per-op ledger obligation, discharged from `Post`. -/
  ledgerVC : ∀ op ∈ ops, ∀ c ms sg ix, Inv c → Adm c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
    P.ok c pid ms sg ix = true → Post op c ms sg ix (P.run c pid ms sg ix).accts →
    Inv (P.run c pid ms sg ix)
  /-- States that establish the ledger invariant. -/
  Genesis : Chain → Prop
  genesis_inv : ∀ c, Genesis c → Inv c
  /-- External (non-program) steps the contract's traces may contain. -/
  Env : Chain → Chain → Prop
  env_inv : ∀ c c', Inv c → Env c c' → Inv c'
  /-- A clock advance keeps the ledger invariant. -/
  tick_inv : ∀ c (slot : UInt64), Inv c → c.slot.toNat ≤ slot.toNat → Inv { c with slot := slot }
  /-- Keys an op may change (`none`: the contract makes no frame claim for this op). -/
  footprint : UInt8 → List TxAccMeta → Option (List Pubkey)
  /-- Funded accounts outside a claimed footprint are unchanged by successful transactions. -/
  frameVC : ∀ op ∈ ops, ∀ c ms sg ix fp, footprint op ms = some fp → Adm c ms sg ix → 0 < ix.size →
    byteArrayRead ix 0 = op → P.ok c pid ms sg ix = true → ∀ k ∉ fp,
    (c.acctOrEmpty k).lamports ≠ 0 → (P.run c pid ms sg ix).accts k = c.accts k

namespace ProgramContract

variable {P : ProgramDispatch} {pid : Pubkey} (K : ProgramContract P pid)
  {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}

/-- One step of a contract trace: a successful admissible transaction, a clock advance, or an external
    step that is both Agave-benign (`DslChainStep`) and allowed by `K.Env`. -/
inductive Step (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    Chain → LivenessEvent → Chain → Prop where
  | tx (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (adm : K.Adm c ms sg ix) (sign : ∀ k ∈ sg, allowedSigners k ∧ ¬ isOffCurve k)
      (ok : P.ok c pid ms sg ix = true) :
      Step isOffCurve isProgPda allowedSigners c (.tx ms sg ix) (P.run c pid ms sg ix)
  | slotAdvance (c : Chain) (slot : UInt64) (hGe : c.slot.toNat ≤ slot.toNat) :
      Step isOffCurve isProgPda allowedSigners c (.slotAdvance slot) { c with slot := slot }
  | env {c c' : Chain}
      (benign : DslChainStep pid P.entrypoint P.cpiHandler isOffCurve isProgPda allowedSigners
        c .externalBenign c')
      (allowed : K.Env c c') :
      Step isOffCurve isProgPda allowedSigners c .externalBenign c'

/-- Every contract step is a real `DslChainStep` of the program's entrypoint. -/
theorem Step.toDsl {c c' : Chain} {ev : LivenessEvent}
    (h : K.Step isOffCurve isProgPda allowedSigners c ev c') :
    DslChainStep pid P.entrypoint P.cpiHandler isOffCurve isProgPda allowedSigners c ev c' := by
  cases h with
  | tx ms sg ix _ sign ok =>
    cases hEx : P.exec c pid ms sg ix with
    | err e t => simp [ProgramDispatch.ok, hEx, Contract.succeeded] at ok
    | ok u sPost =>
      have hRun : P.run c pid ms sg ix = commitTx c ms sg sPost := by
        simp [ProgramDispatch.run, hEx, commitStep]
      rw [hRun]
      exact .dslTx c ms sg ix sPost sign (by
        rw [serializeTxWithCpi_stackSp]
        exact hEx)
  | slotAdvance slot hGe => exact .slotAdvance c slot hGe
  | env benign _ => exact benign

/-- A contract trace is a `DslChainReach` of the program's entrypoint. -/
theorem reach_toDsl {c0 cN : Chain} {tr : List LivenessEvent}
    (h : ReachChain (K.Step isOffCurve isProgPda allowedSigners) c0 cN tr) :
    DslChainReach pid P.entrypoint P.cpiHandler isOffCurve isProgPda allowedSigners c0 cN tr := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (Step.toDsl K hs) ih

/-- A successful admissible transaction has non-empty data and an assigned opcode. -/
theorem assigned_of_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (adm : K.Adm c ms sg ix) (ok : P.ok c pid ms sg ix = true) :
    0 < ix.size ∧ byteArrayRead ix 0 ∈ K.ops := by
  refine Classical.byContradiction fun hNot => ?_
  have h : ix.size = 0 ∨ byteArrayRead ix 0 ∉ K.ops := by
    rcases Nat.eq_zero_or_pos ix.size with h0 | hPos
    · exact .inl h0
    · exact .inr fun hMem => hNot ⟨hPos, hMem⟩
  rw [K.closed c ms sg ix adm h] at ok
  cases ok

/-- The ledger invariant is preserved by every contract step, through `step` and `ledgerVC`. -/
theorem step_inv {c c' : Chain} {ev : LivenessEvent} (hInv : K.Inv c)
    (h : K.Step isOffCurve isProgPda allowedSigners c ev c') : K.Inv c' := by
  cases h with
  | tx ms sg ix adm _ ok =>
    obtain ⟨hPos, hMem⟩ := K.assigned_of_ok adm ok
    exact K.ledgerVC _ hMem c ms sg ix hInv adm hPos rfl ok (K.step _ hMem c ms sg ix adm hPos rfl ok)
  | slotAdvance slot hGe => exact K.tick_inv c slot hInv hGe
  | env _ allowed => exact K.env_inv _ _ hInv allowed

/-- **Trace**: from any genesis state, every contract trace preserves the ledger invariant. -/
theorem trace {c0 cN : Chain} {tr : List LivenessEvent} (hGen : K.Genesis c0)
    (h : ReachChain (K.Step isOffCurve isProgPda allowedSigners) c0 cN tr) : K.Inv cN :=
  h.preserves (fun _ _ _ hInv hs => K.step_inv hInv hs) (K.genesis_inv _ hGen)

/-- **Frame**: for an op with a claimed footprint, every admissible transaction (successful or
    rolled back) leaves each funded account outside the footprint unchanged. -/
theorem frame {op : UInt8} (hOpMem : op ∈ K.ops) {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {fp : List Pubkey} (hFp : K.footprint op ms = some fp)
    (adm : K.Adm c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    {k : Pubkey} (hk : k ∉ fp) (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (P.run c pid ms sg ix).accts k = c.accts k := by
  cases hEx : P.exec c pid ms sg ix with
  | err e t => simp [ProgramDispatch.run, hEx, commitStep]
  | ok u sPost =>
    have ok : P.ok c pid ms sg ix = true := by simp [ProgramDispatch.ok, hEx, Contract.succeeded]
    exact K.frameVC op hOpMem c ms sg ix fp hFp adm hPos hOp ok k hk live

/-- A rejected opcode (or empty data) changes no account. -/
theorem frame_closed {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (adm : K.Adm c ms sg ix) (h : ix.size = 0 ∨ byteArrayRead ix 0 ∉ K.ops) :
    (P.run c pid ms sg ix).accts = c.accts := by
  have hNo := K.closed c ms sg ix adm h
  cases hEx : P.exec c pid ms sg ix with
  | err e t => simp [ProgramDispatch.run, hEx, commitStep]
  | ok u sPost => simp [ProgramDispatch.ok, hEx, Contract.succeeded] at hNo

/-! ### 3. Liveness stages -/

/-- One-transaction stage: `Pre` gives an admissible, signed, successful transaction. -/
theorem txStage {Pre Post : Chain → Prop} {Rel : Chain → Chain → Prop}
    (ms : Chain → List TxAccMeta) (sg : Chain → List Pubkey) (ix : Chain → ByteArray)
    (h : ∀ c, Pre c → K.Adm c (ms c) (sg c) (ix c) ∧
      (∀ k ∈ sg c, allowedSigners k ∧ ¬ isOffCurve k) ∧ P.ok c pid (ms c) (sg c) (ix c) = true ∧
      Post (P.run c pid (ms c) (sg c) (ix c)) ∧ Rel c (P.run c pid (ms c) (sg c) (ix c))) :
    LivenessStage (K.Step isOffCurve isProgPda allowedSigners) Pre Post Rel :=
  ⟨fun c hPre => by
    obtain ⟨adm, sign, ok, post, rel⟩ := h c hPre
    exact ⟨_, _, .single (.tx c _ _ _ adm sign ok), post, rel⟩⟩

/-- Clock-advance stage (waiting out a time lock). -/
theorem waitStage {Pre Post : Chain → Prop} (target : Chain → UInt64)
    (hGe : ∀ c, Pre c → c.slot.toNat ≤ (target c).toNat)
    (hPost : ∀ c, Pre c → Post { c with slot := target c }) :
    LivenessStage (K.Step isOffCurve isProgPda allowedSigners) Pre Post
      (fun c c' => c' = { c with slot := target c }) :=
  ⟨fun c hPre => ⟨_, _, .single (.slotAdvance c (target c) (hGe c hPre)), hPost c hPre, rfl⟩⟩

/-- Liveness stage of an `ExitStepIff` op: an enabled, admissible transaction commits exactly `Eff`. -/
theorem exitStage {n : Nat} {op : UInt8} {roles : Fin n → DupRole}
    {Pre Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop} {eff : Option (SplEffectSpec n)}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hStep : ExitStepIff P op roles Pre Enabled eff Eff)
    {Start Post : Chain → Prop} {Rel : Chain → Chain → Prop}
    (ms : Chain → List TxAccMeta) (sg : Chain → List Pubkey) (ix : Chain → ByteArray)
    (hSetup : ∀ c, Start c → K.Adm c (ms c) (sg c) (ix c) ∧
      (∀ k ∈ sg c, allowedSigners k ∧ ¬ isOffCurve k) ∧
      ∃ (S : PrefixWithDup n roles c (ms c) (sg c) (ix c) pid),
        0 < (ix c).size ∧ byteArrayRead (ix c) 0 = op ∧
        let x := Query.inputs c (ms c) (sg c) (ix c) pid (resolvedSlotIdx roles (ms c) S.lenLe)
        let s : Scope := ⟨pid, ms c, sg c⟩
        Pre x s c ∧ Enabled x s c ∧ SplPre eff x c ∧
        ∀ c', c'.accts = Eff x s c → c'.slot = c.slot → Post c' ∧ Rel c c') :
    LivenessStage (K.Step isOffCurve isProgPda allowedSigners) Start Post Rel :=
  K.txStage ms sg ix fun c hStart => by
    obtain ⟨adm, sign, S, hPos, hOp, hPre, hEn, hSpl, hPost⟩ := hSetup c hStart
    have hIff := hStep.1 c pid (ms c) (sg c) (ix c) S hPos hOp hPre
    have hSlot : (P.run c pid (ms c) (sg c) (ix c)).slot = c.slot := by
      cases hEx : P.exec c pid (ms c) (sg c) (ix c) with
      | err e t => simp [ProgramDispatch.run, hEx, commitStep]
      | ok u sPost => simp [ProgramDispatch.run, hEx, commitStep, commitTx]
    have done := hPost _ (hIff.2.2.2 ⟨hEn, hSpl⟩) hSlot
    exact ⟨adm, sign, hIff.1.mpr ⟨hEn, hSpl⟩, done.1, done.2⟩

/-- **Liveness**: two stages compose (`composeLiveness`), and the composite keeps the ledger
    invariant. -/
theorem liveness {P0 P1 P2 : Chain → Prop} {R1 R2 R : Chain → Chain → Prop}
    (first : LivenessStage (K.Step isOffCurve isProgPda allowedSigners) P0 P1 R1)
    (second : LivenessStage (K.Step isOffCurve isProgPda allowedSigners) P1 P2 R2)
    (hRel : ∀ c0 c1 c2, P0 c0 → P1 c1 → P2 c2 → R1 c0 c1 → R2 c1 c2 → R c0 c2) :
    LivenessStage (K.Step isOffCurve isProgPda allowedSigners)
      (fun c => P0 c ∧ K.Inv c) (fun c => P2 c ∧ K.Inv c) R :=
  (composeLiveness first second hRel).withInvariant fun _ _ _ hInv hs => K.step_inv hInv hs

end ProgramContract

/-! ### 3. Instructions of other programs -/

/-- One instruction of some program other than `pid`, under the Solana runtime rules
    (`AgaveExternalIxStep`), signed by any keys. The runtime keeps the owner and data of every account
    that program does not own, and gives it only all-zero accounts.

    **NOT covered:** the program at `pid` being entered by CPI from another program (the matcher
    audits add that step as `ProgramContract.CalleeStep.cpi`). Also a transaction of another program
    that reaches a second program by CPI, which then writes accounts the outer program does not own
    (for example a DEX whose CPI to System debits a wallet). -/
def outsideStep (pid : Pubkey) (c c' : Chain) : Prop :=
  ∃ ext, ext ≠ pid ∧
    AgaveExternalIxStep ext (fun _ => False) (fun _ => False) (fun _ => True) c c'

/-- An outside step is an external step of the underlying `DslChainStep` relation when that
    relation lets every key sign and marks no key as a program address. -/
theorem outsideStep_benign {P : ProgramDispatch} {pid : Pubkey} {c c' : Chain}
    (h : outsideStep pid c c') :
    DslChainStep pid P.entrypoint P.cpiHandler (fun _ => False) (fun _ => False) (fun _ => True)
      c .externalBenign c' := by
  obtain ⟨ext, hNe, hExt⟩ := h
  have E := agaveExternalIxStep_to_agaveExternalEffects hNe hExt
  exact .externalBenign E.1 E.2.1 E.2.2.1 E.2.2.2

/-- A contract whose `Env` allows an outside step has it in its traces, at the signer parameters
    under which every key may sign. -/
theorem ProgramContract.step_outside {P : ProgramDispatch} {pid : Pubkey}
    (K : ProgramContract P pid) {c c' : Chain} (h : outsideStep pid c c') (allowed : K.Env c c') :
    K.Step (fun _ => False) (fun _ => False) (fun _ => True) c .externalBenign c' :=
  .env (outsideStep_benign h) allowed

/-- An outside step keeps the owner and data of every account owned by `pid`. -/
theorem outsideStep.keeps {pid k : Pubkey} {c c' : Chain} {a : ChainAcct}
    (h : outsideStep pid c c') (hk : c.accts k = some a) (hOwn : a.owner = pid) :
    ∃ a', c'.accts k = some a' ∧ a'.owner = pid ∧ a'.data = a.data := by
  obtain ⟨ext, hNe, hExt⟩ := h
  obtain ⟨_, _, hPost⟩ := hExt.ownerRule k a hk (by
    rw [hOwn]
    exact hNe.symm)
  exact ⟨_, hPost, hOwn, rfl⟩

/-- After an outside step, an account owned by `pid` either was owned by `pid` with the same data,
    or holds only zero bytes. -/
theorem outsideStep.owned {pid k : Pubkey} {c c' : Chain} {a' : ChainAcct}
    (h : outsideStep pid c c') (hk : c'.accts k = some a') (hOwn : a'.owner = pid) :
    (∃ a, c.accts k = some a ∧ a.owner = pid ∧ a.data = a'.data) ∨
      ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0 := by
  by_cases hOld : ∃ a, c.accts k = some a ∧ a.owner = pid
  · obtain ⟨a, ha, hO⟩ := hOld
    obtain ⟨b, hb, _, hData⟩ := h.keeps ha hO
    cases Option.some.inj (hk.symm.trans hb)
    exact .inl ⟨a, ha, hO, hData.symm⟩
  · obtain ⟨ext, hNe, hExt⟩ := h
    refine .inr (hExt.assignZeroInit pid k a' hNe.symm ?_ hk hOwn)
    cases ha : c.accts k with
    | none => exact .inl rfl
    | some a => exact .inr ⟨a, rfl, fun hO => hOld ⟨a, ha, hO⟩⟩

end Percolator.Audit

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."
