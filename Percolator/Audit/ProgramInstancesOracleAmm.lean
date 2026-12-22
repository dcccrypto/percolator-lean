import Percolator.Audit.ProgramInstancesMatchers
import Percolator.Matchers.Proofs.OracleAmmMatcher
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ProgramInstancesOracleAmm

`ProgramContract` over the real `Percolator.OracleAmmMatcher.dispatch`, for one context account
`key`, under the default CPI runtime (the program makes no CPI).
- Opcodes: 0 `InitOracleAmm`, 2 `OracleAmmQuote`, 3 `RequestAmmExit`, 4 `CancelAmmExit`.
- `Inv`: `key` is owned by `pid` and holds a context with the return magic and the pinned identity
  fields `lpPfl`, `dex`, `percolatorProg`, `allowedCount`, `cooldownSlots`, `paused` and the eight
  allowed markets.
- `Post` / `footprint`: a successful transaction changes only the first account.
- `Adm`: serialization bounds and funded writable accounts. Aliased accounts are not excluded.
- `Env`: `outsideStep`, one instruction of any other program under the runtime rules. No SPL Token
  assumption is needed: the invariant reads only the program-owned context account.
- CPI entry: `outsideStep` does not include it. The `*_cpi_binding_trace` theorems add it as
  `ProgramContract.CalleeStep.cpi` (Core Op 23 is how a matcher is normally called).
The quote witness comes from the audit non-vacuity theorem and is a step of this contract.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslLiveness
open Percolator Percolator.Matchers.Impl Percolator.Matchers.Audit Percolator.Matchers.Proofs

/-- Identity fields that Ops 2, 3 and 4 preserve and a second Op 0 cannot overwrite. -/
structure AmmPin where
  lpPfl : Pubkey
  dex : Pubkey
  percolatorProg : Pubkey
  allowedCount : UInt8
  cooldownSlots : UInt64
  paused : UInt8
  allowed : Nat → UInt64

/-- `data` holds an initialized oracle AMM context with identity `v`. -/
def AmmHeld (v : AmmPin) (data : ByteArray) : Prop :=
  (readAmmCtx data).ret.magic = MAGIC_MRET ∧ (readAmmCtx data).lpPfl = v.lpPfl ∧
    (readAmmCtx data).dex = v.dex ∧ (readAmmCtx data).percolatorProg = v.percolatorProg ∧
    (readAmmCtx data).allowedCount = v.allowedCount ∧
    (readAmmCtx data).cooldownSlots = v.cooldownSlots ∧ (readAmmCtx data).paused = v.paused ∧
    ∀ i, i < MAX_LEGS.toNat → readAmmAllowed data i = v.allowed i

/-- `key` is owned by `pid` and holds an oracle AMM context with identity `v`. -/
def AmmBound (pid key : Pubkey) (v : AmmPin) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ AmmHeld v a.data

theorem amm_post {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {op : UInt8} (hMem : op ∈ [0, 2, 3, 4]) (hB : AgaveTxBounds c ms sg ix)
    (live : Live c ms) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (ok : oracleAmmOk c pid ms sg ix = true) :
    CtxPost (fun d => (readAmmCtx d).ret.magic) AmmHeld op c ms
      (runOracleAmm c pid ms sg ix).accts := by
  have exit : byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 → op ≠ 0 →
      CtxPost (fun d => (readAmmCtx d).ret.magic) AmmHeld op c ms
      (runOracleAmm c pid ms sg ix).accts := fun h34 hNe => by
    obtain ⟨ctx, lpPfl, lpOwner, rest, ctx', hMs, hRest⟩ :=
      oracleAmmExitControlAuthCooldownAndFrame_proved c pid ms sg ix hB live hPos h34 ok
    obtain ⟨_, _, _, _, _, _, _, _, _, hCtx, hKeep, hMagic, hLp, hDex, hProg, hCount, hCool, hPaused,
      _, _, hList, hFrame⟩ := hRest
    refine ⟨⟨ctx, _, hMs, hFrame⟩, ctx, _, hMs, fun h => absurd h hNe,
      fun _ => ⟨ctx', hCtx, hKeep, ?_⟩⟩
    intro v ⟨_, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hMagic, hLp.trans h1, hDex.trans h2, hProg.trans h3, hCount.trans h4, hCool.trans h5,
      hPaused.trans h6, fun i hi => (hList i hi).trans (h7 i hi)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl
  · obtain ⟨ctx, lpPfl, percProg, rest, ctx', hMs, hRest⟩ :=
      oracleAmmInitPinsPortfolioMarketsAndFrame_proved c pid ms sg ix hB live hPos hOp ok
    obtain ⟨_, _, _, _, hMagic, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, hFrame⟩ := hRest
    exact ⟨⟨ctx, _, hMs, hFrame⟩, ctx, _, hMs, fun _ => hMagic, fun h => absurd rfl h⟩
  · obtain ⟨ctx, feedAcc, lpPfl, rest, ctx', mSlot, hMs, hRest⟩ :=
      oracleAmmQuoteAuthRiskReturnAndFrame_proved c pid ms sg ix hB live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCtx, hKeep, hRet, _, _, _, _, _,
      hLp, hDex, hProg, _, _, _, hPaused, hCount, hCool, hList, hFrame⟩ := hRest
    refine ⟨⟨ctx, _, hMs, hFrame⟩, ctx, _, hMs, fun h => by simp at h,
      fun _ => ⟨ctx', hCtx, hKeep, ?_⟩⟩
    intro v ⟨_, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨by rw [hRet], hLp.trans h1, hDex.trans h2, hProg.trans h3, hCount.trans h4,
      hCool.trans h5, hPaused.trans h6, fun i hi => (hList i hi).trans (h7 i hi)⟩
  · exact exit (.inl hOp) (by decide)
  · exact exit (.inr hOp) (by decide)

/-- The entrypoint rejects empty instruction data. -/
private theorem amm_empty_rejected {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (h : ix.size = 0) :
    oracleAmmOk c pid ms sg ix = false := by
  have h1 : ¬ (1 : UInt64) ≤ UInt64.ofNat ix.size := fun hLe => by
    have hNat := UInt64.le_iff_toNat_le.mp hLe
    rw [ixLen_toNat_of_bounds hB, h] at hNat
    exact absurd hNat (by decide)
  unfold oracleAmmOk Percolator.OracleAmmMatcher.dispatch
  simp only [Bind.bind, SolanaM.bind, parseIxOnly_of_bounds hB, SolanaM.require, ge_iff_le,
    h1, decide_false, Bool.false_eq_true, ↓reduceIte]
  rfl

private def ammHandler (op : UInt8) (input : Ptr) : SolanaM Unit :=
  if op == 0 then Percolator.OracleAmmMatcher.handleInitOracleAmm input
  else if op == 2 then Percolator.OracleAmmMatcher.handleOracleAmmQuote input
  else if op == 3 then Percolator.OracleAmmMatcher.handleRequestAmmExit input
  else if op == 4 then Percolator.OracleAmmMatcher.handleCancelAmmExit input
  else SolanaM.fail PErr.invalidInstruction

private def ammOps : List UInt8 := [0, 2, 3, 4]

/-- `ProgramContract` of OracleAmmMatcher for context account `key` with identity `v`. -/
def oracleAmmContract (pid key : Pubkey) (v : AmmPin) :
    ProgramContract (plainProgram Percolator.OracleAmmMatcher.dispatch) pid where
  ops := ammOps
  handler := ammHandler
  route := fun op _ c ms sg ix hB hPos hOp => by
    subst hOp
    rw [show (plainProgram Percolator.OracleAmmMatcher.dispatch).cpiHandler = defaultCpiHandler
      from rfl, serializeTxWithCpi_default, plainProgram_exec]
    exact oracleAmm_dispatch_eq hB hPos
  Adm := fun c ms sg ix => AgaveTxBounds c ms sg ix ∧ Live c ms
  closed := fun c ms sg ix adm h => by
    rw [plainProgram_ok]
    by_cases h0 : ix.size = 0
    · exact amm_empty_rejected adm.1 h0
    · have hNo := h.resolve_left h0
      simp only [ammOps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNo
      exact (oracleAmmRejectsBadAuthOrInvalidOp_proved c pid ms sg ix adm.1
        (Nat.pos_of_ne_zero h0) (.inr (.inr (.inr (.inr hNo))))).1
  Post := fun op c ms _ _ post => CtxPost (fun d => (readAmmCtx d).ret.magic) AmmHeld op c ms post
  step := fun _ hMem c ms sg ix adm hPos hOp ok => by
    rw [plainProgram_ok] at ok
    rw [plainProgram_run]
    exact amm_post hMem adm.1 adm.2 hPos hOp ok
  Inv := AmmBound pid key v
  ledgerVC := fun _ _ _ _ _ _ inv _ _ _ _ post =>
    post.bound (fun _ _ h => by
      rw [h.1]
      decide) inv
  Genesis := fun c => ∃ c0 ctx rest sg ix,
    AgaveTxBounds c0 (ctx :: rest) sg ix ∧ Live c0 (ctx :: rest) ∧ 0 < ix.size ∧
    byteArrayRead ix 0 = 0 ∧ oracleAmmOk c0 pid (ctx :: rest) sg ix = true ∧ ctx.key = key ∧
    c = runOracleAmm c0 pid (ctx :: rest) sg ix ∧
    ∀ a, c.accts key = some a → AmmHeld v a.data
  genesis_inv := fun c ⟨c0, ctx, rest, sg, ix, hB, live, hPos, hOp, ok, hKey, hc, hView⟩ => by
    obtain ⟨ctx2, lpPfl, percProg, rest2, ctx', hMs, hRest⟩ :=
      oracleAmmInitPinsPortfolioMarketsAndFrame_proved c0 pid _ sg ix hB live hPos hOp ok
    obtain ⟨_, _, hPid, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCtx, hKeep, _⟩ := hRest
    cases (List.cons.inj hMs).1
    subst hc hKey
    exact ⟨ctx', hCtx, hKeep.trans hPid, hView ctx' hCtx⟩
  Env := outsideStep pid
  env_inv := fun _ _ ⟨_, ha, hOwn, held⟩ env => by
    obtain ⟨a', ha', hOwn', hData⟩ := env.keeps ha hOwn
    exact ⟨a', ha', hOwn', hData ▸ held⟩
  tick_inv := fun _ _ inv _ => inv
  footprint := fun _ ms => some ((ms.take 1).map TxAccMeta.key)
  frameVC := fun op hMem c ms sg ix fp hFp adm hPos hOp ok k hk _ => by
    rw [plainProgram_ok] at ok
    rw [plainProgram_run]
    cases hFp
    exact (amm_post hMem adm.1 adm.2 hPos hOp ok).1.frame hk

/-- Across every contract trace from a successful `InitOracleAmm`, the context stays owned by the
    program and keeps its portfolio, dex, program, allowlist, cooldown and pause flag. A trace
    consists of top-level OracleAmmMatcher transactions (`Adm`), clock advances, and instructions of
    other programs (`outsideStep`). With CPI entry: `oracleAmm_cpi_binding_trace`. -/
theorem oracleAmm_binding_trace {pid key : Pubkey} {v : AmmPin} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} {c0 cN : Chain} {tr : List LivenessEvent}
    (hGen : (oracleAmmContract pid key v).Genesis c0)
    (h : ReachChain ((oracleAmmContract pid key v).Step isOffCurve isProgPda allowed) c0 cN tr) :
    AmmBound pid key v cN :=
  (oracleAmmContract pid key v).trace hGen h

/-- `oracleAmm_binding_trace` with the matcher also entered by CPI (`CalleeStep.cpi`, the Core Op 23
    path): the context stays owned by the
    program and keeps its identity and allowlist. See `CalleeStep` for what the step models. -/
theorem oracleAmm_cpi_binding_trace {pid key : Pubkey} {v : AmmPin} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} {c0 cN : Chain} {tr : List LivenessEvent}
    (hGen : (oracleAmmContract pid key v).Genesis c0)
    (h : ReachChain ((oracleAmmContract pid key v).CalleeStep isOffCurve isProgPda allowed) c0 cN tr) :
    AmmBound pid key v cN :=
  (oracleAmmContract pid key v).callee_trace hGen h

/-- Frame corollary: no op of the contract changes a funded account other than the context. -/
theorem oracleAmm_frame {pid key k : Pubkey} {v : AmmPin} {op : UInt8} (hMem : op ∈ [0, 2, 3, 4])
    {c : Chain} {ctx : TxAccMeta} {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (adm : (oracleAmmContract pid key v).Adm c (ctx :: rest) sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = op) (hk : k ≠ ctx.key) (live : (c.acctOrEmpty k).lamports ≠ 0) :
    ((plainProgram Percolator.OracleAmmMatcher.dispatch).run c pid (ctx :: rest) sg ix).accts k =
      c.accts k :=
  (oracleAmmContract pid key v).frame (op := op) (fp := [ctx.key]) hMem rfl adm hPos hOp
    (by simpa using hk) live

/-- The identity stored in a context's bytes. -/
def ammPinOf (data : ByteArray) : AmmPin :=
  ⟨(readAmmCtx data).lpPfl, (readAmmCtx data).dex, (readAmmCtx data).percolatorProg,
    (readAmmCtx data).allowedCount, (readAmmCtx data).cooldownSlots, (readAmmCtx data).paused,
    readAmmAllowed data⟩

/-- Non-vacuity of Op 2: from a state satisfying `Inv` for its own context, a quote with a positive
    fill is a step of `oracleAmmContract` (every key may sign, none is off curve). -/
theorem oracleAmm_quote_nonempty : ∃ c pid ctx rest sg ix,
    let ms : List TxAccMeta := ctx :: rest
    let K := oracleAmmContract pid ctx.key (ammPinOf (c.acctOrEmpty ctx.key).data)
    let P := plainProgram Percolator.OracleAmmMatcher.dispatch
    K.Inv c ∧ K.Adm c ms sg ix ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧
      P.ok c pid ms sg ix = true ∧
      K.Step (fun _ => False) (fun _ => False) (fun _ => True) c (.tx ms sg ix)
        (P.run c pid ms sg ix) ∧
      0 < readQuoteQty ((P.run c pid ms sg ix).acctOrEmpty ctx.key).data 0 := by
  obtain ⟨c, _, pid, ms, sg, ix, _, ctx, feedAcc, lpPfl, rest, _, _, hMs, hB, live, hPos, hOp, ok,
    _, hFill, _⟩ := oracleAmmQuoteAuthRiskReturnAndFrameNV_proved
  subst hMs
  obtain ⟨ctx2, _, _, _, _, _, hMs, hRest⟩ :=
    oracleAmmQuoteAuthRiskReturnAndFrame_proved c pid _ sg ix hB live hPos hOp ok
  obtain ⟨_, hPid, hMagic, _⟩ := hRest
  cases (List.cons.inj hMs).1
  obtain ⟨a, ha, hM⟩ := accts_of_data (P := fun d => (readAmmCtx d).ret.magic = MAGIC_MRET) hMagic
    (by decide)
  have hInv : AmmBound pid ctx.key (ammPinOf (c.acctOrEmpty ctx.key).data) c := by
    refine ⟨a, ha, acctOrEmpty_of_accts ha ▸ hPid, ?_⟩
    rw [acctOrEmpty_of_accts ha]
    exact ⟨hM, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have hOk : (plainProgram Percolator.OracleAmmMatcher.dispatch).ok c pid
      (ctx :: feedAcc :: lpPfl :: rest) sg ix = true := (plainProgram_ok ..).trans ok
  refine ⟨c, pid, ctx, _, sg, ix, hInv, ⟨hB, live⟩, hPos, hOp, hOk,
    .tx _ _ _ _ ⟨hB, live⟩ (fun _ _ => ⟨trivial, id⟩) hOk, ?_⟩
  rw [plainProgram_run]
  exact hFill

/-- `Genesis` is inhabited by the state after a concrete successful `InitOracleAmm`. -/
theorem oracleAmm_genesis_nonempty : ∃ c0 pid ctx rest sg ix,
    oracleAmmOk c0 pid (ctx :: rest) sg ix = true ∧
    let c := runOracleAmm c0 pid (ctx :: rest) sg ix
    (oracleAmmContract pid ctx.key (ammPinOf (c.acctOrEmpty ctx.key).data)).Genesis c := by
  obtain ⟨c0, pid, ms, sg, ix, hB, live, hPos, hOp, ok⟩ :=
    oracleAmmInitPinsPortfolioMarketsAndFrameNV_proved
  obtain ⟨ctx, lpPfl, percProg, rest, _, hMs, _⟩ :=
    oracleAmmInitPinsPortfolioMarketsAndFrame_proved c0 pid ms sg ix hB live hPos hOp ok
  subst hMs
  refine ⟨c0, pid, ctx, lpPfl :: percProg :: rest, sg, ix, ok, c0, ctx, _, sg, ix, hB, live, hPos,
    hOp, ok, rfl, rfl, fun a ha => ?_⟩
  obtain ⟨ctx2, _, _, _, ctx', hMs, hRest⟩ :=
    oracleAmmInitPinsPortfolioMarketsAndFrame_proved c0 pid _ sg ix hB live hPos hOp ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCtx, _, hMagic, _⟩ := hRest
  cases (List.cons.inj hMs).1
  cases Option.some.inj (ha.symm.trans hCtx)
  rw [acctOrEmpty_of_accts ha]
  exact ⟨hMagic, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."

end Percolator.Audit
