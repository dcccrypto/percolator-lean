import Percolator.Audit.Program
import Percolator.Oracles.Proofs.EwmaOracleCrankPost
import Percolator.Oracles.Proofs.EwmaOracleSettle
import Percolator.Oracles.Proofs.EwmaOracleNV
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ProgramInstancesOracle

`ProgramContract` over the real `Percolator.EwmaOracle.dispatch`, for one configuration account
`key` with initialized view `v0`, under any CPI runtime `hCpi`. Only the crank (Op 1) invokes CPI.
`acceptOracleCpi` witnesses that it can succeed.
- `Inv`: `key` still holds a configuration whose birth-immutable fields equal those of `v0`.
- `Post`: exact account frame of each op and preservation of the immutable fields.
- `Adm`: serialization bounds, funded writable accounts, and `key` not passed as the crank's market account
  (slot 1 of Op 1). Op 0 has `ewoPda` in slot 1 and the market in slot 3.
- `Env`: external steps that keep the data of `key`.
The contract has no forward (liveness) witness: the oracle audit promises are backward.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.LinkedCpiAuto Percolator Percolator.EwmaOracle
open Percolator.Oracles.Audit
open Percolator.Oracles.Proofs Percolator.Oracles.Abi Percolator.OracleAdapter

/-- The compiled EWMA oracle under CPI runtime `hCpi`. -/
def ewmaProgram (hCpi : VerifyCpiHandler) : ProgramDispatch :=
  { entrypoint := Percolator.EwmaOracle.dispatch, cpiHandler := hCpi }

theorem ewmaProgram_exec (hCpi : VerifyCpiHandler) (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :
    (ewmaProgram hCpi).exec c pid ms sg ix = ewmaDispatchWith c pid ms sg ix hCpi := rfl

/-! ### CPI-handler independence of the CPI-free ops 0 and 2 -/

/-- One structural step on a `SwapCpiFree` goal, choosing the rule from the head of the program.
    A join point is proved once and then used as a hypothesis, so branches are not duplicated. -/
local syntax "sw_step" : tactic

open Lean Elab Tactic Meta in
local elab_rules : tactic
  | `(tactic| sw_step) => withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let m := target.appArg!.consumeMData
    if let .letE _ t v b _ := m then
      if !v.isLambda then
        let zeta := mkApp target.appFn! (b.instantiate1 v)
        replaceMainGoal [← (← getMainGoal).replaceTargetDefEq zeta]
      else
        let free (e : Expr) : Expr := mkApp target.appFn! e
        let goal ← getMainGoal
        let shared ← forallTelescope t fun xs _ => mkForallFVars xs (free (v.beta xs))
        let body ← withLocalDeclD `jp t fun jp => do
          let hj ← forallTelescope t fun xs _ => mkForallFVars xs (free (mkAppN jp xs))
          mkForallFVars #[jp] (← mkArrow hj (free (b.instantiate1 jp)))
        let sharedGoal ← mkFreshExprSyntheticOpaqueMVar shared
        let bodyGoal ← mkFreshExprSyntheticOpaqueMVar body
        goal.assign (mkApp2 bodyGoal v sharedGoal)
        let (_, joined) ← sharedGoal.mvarId!.intros
        let (_, rest) ← bodyGoal.mvarId!.introN 2
        replaceMainGoal [joined, rest]
    else if m.getAppFn.isFVar then
      let goal ← getMainGoal
      for d in ← getLCtx do
        if !d.isImplementationDetail && d.type.isForall then
          let s ← saveState
          try
            replaceMainGoal (← goal.apply d.toExpr)
            return
          catch _ => s.restore
      throwError "sw_step: no join point hypothesis"
    else if m.isHeadBetaTarget then
      evalTactic (← `(tactic| dsimp only))
    else
      let some f := m.getAppFn.constName? | throwError "sw_step: no head constant"
      if f == ``Bind.bind then
        evalTactic (← `(tactic| with_reducible refine SwapCpiFree.bind ?_ (fun _ => ?_)))
      else if f == ``ite then
        evalTactic (← `(tactic| refine SwapCpiFree.ite _ (fun _ => ?_) (fun _ => ?_)))
      else if let some app ← matchMatcherApp? m then
        let goal ← getMainGoal
        if let .reduced e ← reduceMatcher? m then
          replaceMainGoal [← goal.replaceTargetDefEq (mkApp target.appFn! e)]
        else
          let some discr := app.discrs[0]? | throwError "sw_step: match without discriminant"
          let pairs ← (collectFVars {} discr).fvarIds.filterM fun x => do
            return (← whnfR (← x.getType)).isAppOf ``Prod
          let some x := pairs[0]? <|> discr.fvarId? | throwError "sw_step: stuck match"
          replaceMainGoal ((← goal.cases x).toList.map (·.mvarId))
      else
        let rule := ``SwapCpiFree ++ Name.mkSimple f.getString!
        if (← getEnv).contains rule then
          let goal ← getMainGoal
          replaceMainGoal (← goal.apply (← mkConstWithFreshMVarLevels rule))
        else
          evalTactic (← `(tactic| split))

/-- Opcode routing of the EWMA oracle. -/
def ewmaHandler (op : UInt8) (input : Ptr) : SolanaM Unit :=
  if op == 0 then handleInitEwmaOracle input
  else if op == 1 then EwmaOracle.handleCrank input
  else if op == 2 then handleTriggerSettle input
  else SolanaM.fail PErr.invalidInstruction

private theorem sw_clock : SwapCpiFree getClockSlotAndTs := by
  unfold getClockSlotAndTs
  repeat' sw_step

private theorem writeBytes_swapCpi (h : VerifyCpiHandler) (l : List (List UInt8))
    (bs : List UInt8) : ∀ (s : SvmState) (a : UInt64),
      (swapCpi h l s).writeBytes a bs = swapCpi h l (s.writeBytes a bs) := by
  induction bs with
  | nil => exact fun _ _ => rfl
  | cons b bs ih =>
    intro s a
    unfold SvmState.writeBytes
    rw [swapCpi_writeU8, ih]

private theorem readBytes_swapCpi (h : VerifyCpiHandler) (l : List (List UInt8))
    (s : SvmState) (n : Nat) : ∀ p : UInt64,
      (swapCpi h l s).readBytes p n = s.readBytes p n := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro p
    unfold SvmState.readBytes
    rw [ih]
    rfl

private theorem readSliceVec_swapCpi (h : VerifyCpiHandler) (l : List (List UInt8))
    (s : SvmState) (n : Nat) : ∀ p : UInt64,
      (swapCpi h l s).readSliceVec p n = s.readSliceVec p n := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro p
    unfold SvmState.readSliceVec
    simp only [ih, readBytes_swapCpi, swapCpi_readU64]

private theorem sw_sha (vals count result : UInt64) :
    SwapCpiFree (sysSha256 vals count result) := by
  intro hCpi linked s
  by_cases hc : (result == 0 || (count != 0 && (vals == 0 || vals.toNat % 8 != 0)) ||
    decide (count > 20000)) = true
  all_goals simp only [sysSha256, hc, Bool.false_eq_true, ↓reduceIte, readSliceVec_swapCpi,
    writeBytes_swapCpi]

private theorem sw_pda (cfg ewoPda : AccountView) (bump : UInt8) (progId : Ptr) :
    SwapCpiFree (verifyEwoPda cfg ewoPda bump progId) := by
  unfold verifyEwoPda
  repeat' first
    | with_reducible exact sw_sha _ _ _
    | sw_step

private theorem sw_init (input : Ptr) : SwapCpiFree (handleInitEwmaOracle input) := by
  unfold handleInitEwmaOracle
  repeat' first
    | with_reducible exact sw_clock
    | with_reducible exact sw_pda _ _ _ _
    | sw_step

private theorem sw_div (hi lo denom : UInt64) : SwapCpiFree (divU128By64 hi lo denom) := by
  unfold divU128By64
  repeat' sw_step

private theorem sw_divCeil (hi lo denom : UInt64) : SwapCpiFree (divU128By64Ceil hi lo denom) := by
  unfold divU128By64Ceil
  repeat' first
    | with_reducible exact sw_div _ _ _
    | sw_step

private theorem sw_scale (val negExp : UInt64) : SwapCpiFree (scaleU64ToE6 val negExp) := by
  unfold scaleU64ToE6
  repeat' sw_step

private theorem sw_scaleCeil (val negExp : UInt64) : SwapCpiFree (scaleU64ToE6Ceil val negExp) := by
  unfold scaleU64ToE6Ceil
  repeat' first
    | with_reducible exact sw_scale _ _
    | sw_step

private theorem sw_scale128 (hi lo dec : UInt64) : SwapCpiFree (scaleU128ToE6 hi lo dec) := by
  unfold scaleU128ToE6
  repeat' first
    | with_reducible exact sw_div _ _ _
    | with_reducible exact sw_scale _ _
    | sw_step

private theorem sw_feed (feed : AccountView) (key owner fid : Ptr) (ty : UInt8) (pin stale : Bool)
    (maxAge slot ts : UInt64) :
    SwapCpiFree (parseOracleFeed feed key owner fid ty pin stale maxAge slot ts) := by
  unfold parseOracleFeed
  repeat' first
    | with_reducible exact sw_divCeil _ _ _
    | with_reducible exact sw_div _ _ _
    | with_reducible exact sw_scale _ _
    | with_reducible exact sw_scaleCeil _ _
    | with_reducible exact sw_scale128 _ _ _
    | sw_step

private theorem sw_settle (input : Ptr) : SwapCpiFree (EwmaOracle.handleTriggerSettle input) := by
  unfold EwmaOracle.handleTriggerSettle
  repeat' first
    | with_reducible exact sw_clock
    | with_reducible exact sw_feed _ _ _ _ _ _ _ _ _ _
    | sw_step

private theorem commitAcctsGo_swapCpi (hCpi : VerifyCpiHandler) (s : SvmState)
    (metas : List TxAccMeta) (specs : List SerializedAccSpec) (ms : List TxAccMeta) :
    ∀ (i : Nat) (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct),
      commitAcctsGo metas specs (swapCpi hCpi [] s) i ms ss acc =
        commitAcctsGo metas specs s i ms ss acc := by
  induction ms with
  | nil => exact fun _ _ _ => rfl
  | cons m ms ih =>
    intro i ss acc
    cases ss with
    | nil => rfl
    | cons sp ss =>
      unfold commitAcctsGo
      rw [ih]
      rfl

/-- Ops other than the crank behave identically under every CPI runtime. -/
theorem ewmaProgram_cpi_free (hCpi : VerifyCpiHandler) {c : Chain} {pid : Pubkey}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 0 ∨ byteArrayRead ix 0 = 2) :
    (ewmaProgram hCpi).ok c pid ms sg ix = ewmaOk c pid ms sg ix ∧
      (ewmaProgram hCpi).run c pid ms sg ix = runEwma c pid ms sg ix := by
  have hFree : SwapCpiFree (ewmaHandler (byteArrayRead ix 0) ACC_MEM_LO) := by
    rcases hOp with h | h
    · rw [h]
      exact sw_init _
    · rw [h]
      exact sw_settle _
  have route : ∀ h : VerifyCpiHandler, ewmaDispatchWith c pid ms sg ix h =
      ewmaHandler (byteArrayRead ix 0) ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid h) := by
    intro h
    refine (ewo_dispatch_with_eq_op (pid := pid) (cpiH := h) hB hPos).trans ?_
    unfold ewmaHandler
    split
    · rfl
    · split
      · rfl
      · split
        all_goals rfl
  have hSwap : serializeTxWithCpi c ms sg ix pid hCpi =
      swapCpi hCpi [] (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) := rfl
  have okD : (ewmaProgram defaultCpiHandler).ok c pid ms sg ix = ewmaOk c pid ms sg ix := by
    unfold ProgramDispatch.ok ProgramDispatch.exec ewmaOk
    rw [show (ewmaProgram defaultCpiHandler).cpiHandler = defaultCpiHandler from rfl,
      serializeTxWithCpi_default]
    rfl
  have runD : (ewmaProgram defaultCpiHandler).run c pid ms sg ix = runEwma c pid ms sg ix := by
    unfold ProgramDispatch.run ProgramDispatch.exec runEwma executeChainTxn
    rw [show (ewmaProgram defaultCpiHandler).cpiHandler = defaultCpiHandler from rfl,
      serializeTxWithCpi_default]
    rfl
  rw [← okD, ← runD]
  unfold ProgramDispatch.ok ProgramDispatch.run
  rw [ewmaProgram_exec, ewmaProgram_exec, route, route, hSwap]
  cases hD : ewmaHandler (byteArrayRead ix 0) ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) with
  | ok u s' =>
    rw [hFree.ok hCpi [] hD]
    cases u
    refine ⟨rfl, ?_⟩
    simp only [commitStep, commitTx, commitAcctsGo_swapCpi]
  | err e s' =>
    rw [hFree.err hCpi [] hD]
    exact ⟨rfl, rfl⟩

/-- Per-op effect on the accounts: `cfg` is the first account. The crank's (Op 1) market is
    the second. Op 0 has `ewoPda` there, its market fourth, and writes only `cfg`. -/
def EwmaPost (op : UInt8) (c : Chain) (ms : List TxAccMeta) (post : Pubkey → Option ChainAcct) :
    Prop :=
  ∃ cfg rest, ms = cfg :: rest ∧
    (op = 0 → (readEwma (c.acctOrEmpty cfg.key).data).magic = 0) ∧
    (op ≠ 0 → ∃ a', post cfg.key = some a' ∧
      EwmaImmutableEq (readEwma a'.data) (readEwma (c.acctOrEmpty cfg.key).data)) ∧
    (∀ k, k ≠ cfg.key → (op = 1 → ∀ m, ms[1]? = some m → k ≠ m.key) → post k = c.accts k)

theorem ewma_post (hCpi : VerifyCpiHandler) {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {op : UInt8} (hMem : op ∈ [0, 1, 2]) (hB : AgaveTxBounds c ms sg ix)
    (live : EwmaLive c ms) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (ok : (ewmaProgram hCpi).ok c pid ms sg ix = true) :
    EwmaPost op c ms ((ewmaProgram hCpi).run c pid ms sg ix).accts := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl
  · have free := ewmaProgram_cpi_free hCpi (pid := pid) hB hPos (.inl hOp)
    rw [free.1] at ok
    rw [free.2]
    obtain ⟨cfg, _, _, _, _, rest, _, hMs, _, _, _, _, _, hMagic, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, hPost⟩ := ewmaInitAuthAndBudget_proved c pid ms sg ix hB live hPos hOp ok
    have hFrame := hPost.2.2
    refine ⟨cfg, _, hMs, fun _ => hMagic, fun h => absurd rfl h, fun k hk _ => ?_⟩
    exact hFrame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk
  · cases hEx : ewmaDispatchWith c pid ms sg ix hCpi with
    | err e t =>
      rw [ProgramDispatch.ok, ewmaProgram_exec, hEx] at ok
      cases ok
    | ok u post =>
      cases u
      obtain ⟨cfg, mkt, liveFeed, ewoPda, percProg, rest, inv, hMs, _, _, _, hPost⟩ :=
        ewmaCrankGuardAndBounds_proved c pid ms sg ix hCpi post hB hPos hOp hEx
      have hRun : ((ewmaProgram hCpi).run c pid ms sg ix).accts = (commitTx c ms sg post).accts := by
        rw [ProgramDispatch.run, ewmaProgram_exec, hEx]
        rfl
      obtain ⟨a', ha, hImm, _, _, _, _, hFrame⟩ := hPost.2.2.2.2.2.2.2.2.2.2.2.2 live
      rw [hRun]
      refine ⟨cfg, _, hMs, fun h => by simp at h, fun _ => ⟨a', ha, hImm⟩, fun k hk hMkt => ?_⟩
      have hm : ms[1]? = some mkt := by
        rw [hMs]
        rfl
      exact hFrame k hk (hMkt rfl mkt hm)
  · have free := ewmaProgram_cpi_free hCpi (pid := pid) hB hPos (.inr hOp)
    rw [free.1] at ok
    rw [free.2]
    obtain ⟨cfg, mkt, settleFeed, percProg, rest, a', hMs, _, _, _, hPost⟩ :=
      ewmaTriggerSettleMonotonicAndFrame_proved c pid ms sg ix hB live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ha, hImm, hRest⟩ := hPost
    refine ⟨cfg, _, hMs, fun h => by simp at h, fun _ => ⟨a', ha, hImm⟩, fun k hk _ => ?_⟩
    exact hRest.2.2.2.2.2.2.2.2 k hk

private theorem immutable_refl (v : EwmaView) : EwmaImmutableEq v v := by
  simp only [EwmaImmutableEq, and_self]

private theorem immutable_trans {v2 v1 v0 : EwmaView} (h21 : EwmaImmutableEq v2 v1)
    (h10 : EwmaImmutableEq v1 v0) : EwmaImmutableEq v2 v0 := by
  unfold EwmaImmutableEq at *
  simp only [h21, h10, and_self]

/-- `key` holds a configuration with the birth-immutable fields of the initialized view `v0`. -/
def EwmaBound (key : Pubkey) (v0 : EwmaView) (c : Chain) : Prop :=
  v0.magic ≠ 0 ∧ ∃ a, c.accts key = some a ∧ EwmaImmutableEq (readEwma a.data) v0

theorem EwmaBound.of_post {key : Pubkey} {v0 : EwmaView} {op : UInt8} {c c' : Chain}
    {ms : List TxAccMeta} (inv : EwmaBound key v0 c)
    (hMkt : op = 1 → ∀ m, ms[1]? = some m → m.key ≠ key)
    (post : EwmaPost op c ms c'.accts) : EwmaBound key v0 c' := by
  obtain ⟨hMagic, a, ha, hImm⟩ := inv
  obtain ⟨cfg, rest, hMs, hInit, hCfg, hFrame⟩ := post
  refine ⟨hMagic, ?_⟩
  by_cases hk : key = cfg.key
  · have hA : c.acctOrEmpty cfg.key = a := by simp [Chain.acctOrEmpty, ← hk, ha]
    rw [hA] at hInit hCfg
    by_cases h0 : op = 0
    · exact absurd (hImm.1.symm.trans (hInit h0)) hMagic
    · obtain ⟨a', ha', hImm'⟩ := hCfg h0
      exact ⟨a', hk ▸ ha', immutable_trans hImm' hImm⟩
  · exact ⟨a, (hFrame key hk fun h1 m hm => (hMkt h1 m hm).symm).trans ha, hImm⟩

/-- `ProgramContract` of the EWMA oracle for configuration account `key`. -/
def ewmaContract (hCpi : VerifyCpiHandler) (pid key : Pubkey) (v0 : EwmaView) :
    ProgramContract (ewmaProgram hCpi) pid where
  ops := [0, 1, 2]
  handler := ewmaHandler
  route := fun op _ c ms sg ix hB hPos hOp => by
    subst hOp
    refine (ewo_dispatch_with_eq_op (pid := pid) (cpiH := hCpi) hB hPos).trans ?_
    unfold ewmaHandler
    split
    · rfl
    · split
      · rfl
      · split
        all_goals rfl
  Adm := fun c ms sg ix => AgaveTxBounds c ms sg ix ∧ EwmaLive c ms ∧
    (byteArrayRead ix 0 = 1 → ∀ m, ms[1]? = some m → m.key ≠ key)
  closed := fun c ms sg ix adm h => by
    have hBad : ix.size = 0 ∨ 3 ≤ byteArrayRead ix 0 := h.imp_right fun hNot => by
      refine UInt8.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun hlt => hNot ?_)
      have hlt' : (byteArrayRead ix 0).toNat < 3 := hlt
      rw [← UInt8.ofNat_toNat (x := byteArrayRead ix 0)]
      rcases (by omega : (byteArrayRead ix 0).toNat = 0 ∨ (byteArrayRead ix 0).toNat = 1 ∨
        (byteArrayRead ix 0).toNat = 2) with h | h | h
      all_goals rw [h]
      all_goals decide
    obtain ⟨⟨e, t, hErr, _⟩, _⟩ := ewmaUnknownOpRejects_proved c pid ms sg ix hCpi adm.1 hBad
    rw [ProgramDispatch.ok, ewmaProgram_exec, hErr]
    rfl
  Post := fun op c ms _ _ post => EwmaPost op c ms post
  step := fun _ hMem _ _ _ _ adm hPos hOp ok => ewma_post hCpi hMem adm.1 adm.2.1 hPos hOp ok
  Inv := EwmaBound key v0
  ledgerVC := fun _ _ _ _ _ _ inv adm _ hOp _ post =>
    inv.of_post (fun h1 => adm.2.2 (hOp.trans h1)) post
  Genesis := fun c => ∃ c0 cfg rest sg ix, AgaveTxBounds c0 (cfg :: rest) sg ix ∧
    EwmaLive c0 (cfg :: rest) ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧
    ewmaOk c0 pid (cfg :: rest) sg ix = true ∧ cfg.key = key ∧
    c = runEwma c0 pid (cfg :: rest) sg ix ∧ ∀ a, c.accts key = some a → readEwma a.data = v0
  genesis_inv := fun c ⟨c0, cfg, rest, sg, ix, hB, live, hPos, hOp, ok, hKey, hc, hView⟩ => by
    obtain ⟨cfg', _, _, _, _, _, a', hMs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, hPost⟩ := ewmaInitAuthAndBudget_proved c0 pid _ sg ix hB live hPos hOp ok
    obtain ⟨hRun, hNew, _⟩ := hPost
    cases (List.cons.inj hMs).1
    subst hc hKey
    have ha : (runEwma c0 pid (cfg :: rest) sg ix).accts cfg.key = some a' := hRun
    have hv := hView a' ha
    refine ⟨?_, a', ha, hv ▸ immutable_refl _⟩
    rw [← hv, hNew]
    decide
  Env := fun c c' => ∀ a, c.accts key = some a → ∃ a', c'.accts key = some a' ∧ a'.data = a.data
  env_inv := fun c c' ⟨hMagic, a, ha, hImm⟩ env => by
    obtain ⟨a', ha', hData⟩ := env a ha
    exact ⟨hMagic, a', ha', hData ▸ hImm⟩
  tick_inv := fun _ _ inv _ => inv
  footprint := fun op ms => some ((ms.take (if op = 1 then 2 else 1)).map TxAccMeta.key)
  frameVC := fun op hMem c ms sg ix fp hFp adm hPos hOp ok k hk _ => by
    obtain ⟨cfg, rest, hMs, _, _, hFrame⟩ := ewma_post hCpi hMem adm.1 adm.2.1 hPos hOp ok
    cases hFp
    refine hFrame k (fun h => hk ?_) fun h1 m hm hEq => hk ?_
    · rw [hMs, h]
      split
      all_goals exact List.mem_cons_self
    · rw [ite_eq_left h1, hEq]
      refine List.mem_map_of_mem (List.mem_of_getElem? (i := 1) ?_)
      rw [List.getElem?_take_of_lt (by decide)]
      exact hm

/-- Across every contract trace from a successful `InitEwmaOracle`, the configuration keeps its
    birth-immutable fields (market, program, feeds, limits, expiry). -/
theorem ewma_binding_trace {hCpi : VerifyCpiHandler} {pid key : Pubkey} {v0 : EwmaView} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} {c0 cN : Chain} {tr : List LivenessEvent}
    (hGen : (ewmaContract hCpi pid key v0).Genesis c0)
    (h : ReachChain ((ewmaContract hCpi pid key v0).Step isOffCurve isProgPda allowed) c0 cN tr) :
    EwmaBound key v0 cN :=
  (ewmaContract hCpi pid key v0).trace hGen h

/-- The oracle genesis predicate is inhabited by the state after a concrete successful
    `InitEwmaOracle`. -/
theorem ewma_genesis_nonempty (hCpi : VerifyCpiHandler) : ∃ c0 pid cfg rest sg ix,
    ewmaOk c0 pid (cfg :: rest) sg ix = true ∧
    let c := runEwma c0 pid (cfg :: rest) sg ix
    (ewmaContract hCpi pid cfg.key (readEwma (c.acctOrEmpty cfg.key).data)).Genesis c := by
  obtain ⟨c, pid, cfg, ewoPda, percProg, mkt, liveFeed, ix, _, hB, live, hSize, hOp, _, ok, _⟩ :=
    ewmaInitAuthAndBudgetNV_proved
  refine ⟨c, pid, ⟨cfg, true⟩, _, [cfg], ix, ok, c, ⟨cfg, true⟩, _, [cfg], ix, hB, live, by omega,
    hOp, ok, rfl, rfl, fun a h => ?_⟩
  simp [Chain.acctOrEmpty, h]

private theorem crankWitnessBounds :
    AgaveTxBounds (ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500)
      ewoCrankMetas [] ewoCrankIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoCrankMetas, crankEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem crankWitnessLive :
    EwmaLive (ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500) ewoCrankMetas := by
  intro k hW a hA
  simp only [ewoCrankMetas, crankEwmaMetas, metaIsWritable, List.any_cons, List.any_nil,
    Bool.or_false, Bool.and_false, Bool.and_true, Bool.or_eq_true,
    beq_iff_eq] at hW
  have hLam : (((ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500).accts k).map
      (·.lamports)) = some 1 := by
    rcases hW with rfl | rfl
    all_goals decide +kernel
  rw [hA] at hLam
  have h1 : a.lamports = 1 := Option.some.inj hLam
  rw [h1]
  decide

/-- Non-vacuity of the crank op: under the accepting `UpdateOracle` runtime, some state satisfying
    `Inv` for its own configuration view has an admissible Op 1 transaction that succeeds, on the same
    `ewmaContract`. -/
theorem ewma_crank_nonempty : ∃ c ms sg ix,
    let K := ewmaContract acceptOracleCpi ewoPid ewoCfgKey
      (readEwma (c.acctOrEmpty ewoCfgKey).data)
    K.Inv c ∧ K.Adm c ms sg ix ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
      (ewmaProgram acceptOracleCpi).ok c ewoPid ms sg ix = true := by
  let c := ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500
  have hSome : (c.accts ewoCfgKey).isSome = true := by decide +kernel
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hSome
  have hMagic : (readEwma (c.acctOrEmpty ewoCfgKey).data).magic ≠ 0 := by decide +kernel
  have hA : c.acctOrEmpty ewoCfgKey = a := by simp [Chain.acctOrEmpty, ha]
  refine ⟨c, _, _, _, ⟨hMagic, a, ha, hA ▸ immutable_refl _⟩,
    ⟨crankWitnessBounds, crankWitnessLive, fun _ m hm => ?_⟩, by decide, rfl, by decide +kernel⟩
  cases Option.some.inj hm
  decide

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."

end Percolator.Audit
