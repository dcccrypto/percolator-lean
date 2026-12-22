import Percolator.Audit.Program
import Percolator.Incentives.Proofs.IncentivesEpochInv
import Percolator.Incentives.Proofs.IncentivesClaimFwd
import Percolator.Incentives.Proofs.IncentivesOp2NV
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ProgramInstancesIncentives

`ProgramContract` over the real `Percolator.IncentivesModule.dispatch` (default CPI runtime), for
one configuration account `cfgKey` and one `epoch`.
- `Inv`: some live target and pool lists satisfy `EpochCapState`.
- Cap trace: the pools' `totalMinted` sum is at most the epoch base mint and
  `terminalEpochMint`. This bounds the module's ledger field, not the SPL mint supply.
- `Post` / `footprint`: a successful op changes only the accounts in named slots. Op 0 may also
  initialize target accounts that had no magic, so it has no key footprint.
- `Adm`: `LocalTxSetup` (distinct instruction keys) and funded writable accounts. The aliased
  Op 6 layout `dest = owner` is therefore not covered.
- `Env`: `outsideStep`, one instruction of any other program under the runtime rules. No SPL Token
  assumption is needed: the invariant reads only accounts owned by `pid`, and the clock.
Liveness: wait until the claim window opens, then `ClaimEpoch`. No forward theorem was found for
`SubmitReceipt` under `Percolator/`, so Submit and Claim are witnessed separately and not
composed.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Proofs Percolator.Incentives.Abi
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

/-- The compiled Incentives module under the default CPI runtime. -/
abbrev incProgram : ProgramDispatch := plainProgram Percolator.IncentivesModule.dispatch

private def incHandler (op : UInt8) (input : Ptr) : SolanaM Unit :=
  if op == 0 then handleInitWithGenesisTargets input
  else if op == 1 then handleInitEpochPool input
  else if op == 2 then handleSubmitReceipt input
  else if op == 3 then handleClaimEpoch input
  else if op == 4 then handleApplyGovProposal input
  else if op == 5 then handleAllocRecord input
  else if op == 6 then handleCloseReceiptCheckpoint input
  else if op == 7 then handleCloseAppliedProposal input
  else if op == 8 then handleVetoPendingActivation input
  else SolanaM.fail IErr.badOp

private def incOps : List UInt8 := (List.range 9).map UInt8.ofNat

/-! ### 1. Per-op account frame -/

/-- Instruction account slots each op may change. -/
def incWrites : UInt8 → List Nat
  | 1 => [2]
  | 2 => [2, 3]
  | 3 => [1, 2, 4, 5]
  | 4 => [0, 2, 3]
  | 5 => [0, 1]
  | 6 => [1, 3]
  | 7 => [2, 3]
  | 8 => [0, 2]
  | _ => []

/-- Keys an op may change. Op 0 has no key footprint: its targets are selected by instruction
    data. -/
def incFootprint (op : UInt8) (ms : List TxAccMeta) : Option (List Pubkey) :=
  if op = 0 then none else some ((incWrites op).filterMap fun i => ms[i]?.map TxAccMeta.key)

/-- The keyed frame of ops 1-8, and the Op 0 rule: besides the configuration it writes only
    accounts that did not yet decode as anything with a target magic. -/
def IncPost (op : UInt8) (c : Chain) (ms : List TxAccMeta) (post : Pubkey → Option ChainAcct) :
    Prop :=
  (∀ fp, incFootprint op ms = some fp → ∀ k ∉ fp, post k = c.accts k) ∧
  (op = 0 → ∃ cfg rest, ms = cfg :: rest ∧
    ∀ k, k ≠ cfg.key → (tgtOf c k).magic ≠ 0 → post k = c.accts k)

private theorem IncPost.of_frame {op : UInt8} {c : Chain} {ms : List TxAccMeta}
    {post : Pubkey → Option ChainAcct} (hOp : op ≠ 0)
    (h : ∀ k, k ∉ (incWrites op).filterMap (fun i => ms[i]?.map TxAccMeta.key) → post k = c.accts k) :
    IncPost op c ms post := by
  refine ⟨fun fp hFp k hk => ?_, fun h0 => absurd h0 hOp⟩
  rw [incFootprint, ite_eq_right hOp] at hFp
  cases hFp
  exact h k hk

theorem inc_post {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {op : UInt8} (hMem : op ∈ incOps) (S : LocalTxSetup c ms sg ix pid)
    (live : IncLive c ms) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (ok : incOk c pid ms sg ix = true) : IncPost op c ms (runInc c pid ms sg ix).accts := by
  have hMem' : op ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8] := hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem'
  rcases hMem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨cfg, mint, tokProg, rest, targets, hMs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, _,
      hFrame⟩ := op0_epoch_inv_spec S live hPos hOp ok
    refine ⟨fun _ h => by simp [incFootprint] at h, fun _ => ⟨cfg, _, hMs, fun k hk hMagic => ?_⟩⟩
    exact hFrame k hk fun hT' => hMagic (hT k hT').1
  · obtain ⟨cfg, target, pool, rest, hMs, _, hRest⟩ := op1_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => hFrame k ?_
    simpa [incWrites, hMs] using hk
  · obtain ⟨cfg, target, pool, chk, receipt, owner, rest, hMs, _, hRest⟩ :=
      op2_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ pool.key ∧ k ≠ chk.key := by simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2
  · obtain ⟨cfg, pool, chk, owner, mint, destTok, incAuth, tokProg, rest, hMs, hRest⟩ :=
      op3_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ pool.key ∧ k ≠ chk.key ∧ k ≠ mint.key ∧ k ≠ destTok.key := by
      simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2.1 h.2.2.1 h.2.2.2
  · obtain ⟨cfg, prop, applied, target, rest, hMs, hRest⟩ := op4_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ cfg.key ∧ k ≠ applied.key ∧ k ≠ target.key := by simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2.1 h.2.2
  · obtain ⟨payer, record, sysProg, rest, hMs, _, hRest⟩ := op5_epoch_inv_spec S live hPos hOp ok
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ payer.key ∧ k ≠ record.key := by simpa [incWrites, hMs] using hk
    have hOp5 := (op5_allocRecord_proved.2.2.1 c pid payer record sysProg rest sg ix (hMs ▸ S)
      (hMs ▸ live) (by omega) hOp (hMs ▸ ok)).2.2.2.2.2.2 k h.1 h.2
    exact hMs ▸ hOp5
  · obtain ⟨cfg, chk, owner, dest, rest, hMs, hRest⟩ := op6_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ chk.key ∧ k ≠ dest.key := by simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2
  · obtain ⟨cfg, prop, applied, dest, rest, hMs, hRest⟩ := op7_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ applied.key ∧ k ≠ dest.key := by simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2
  · obtain ⟨cfg, origProp, target, rest, hMs, hRest⟩ := op8_epoch_inv_spec S live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ := hRest
    refine .of_frame (by decide) fun k hk => ?_
    have h : k ≠ cfg.key ∧ k ≠ target.key := by simpa [incWrites, hMs] using hk
    exact hFrame k h.1 h.2

/-! ### 2. The Incentives `ProgramContract` -/

/-- The epoch cap state of `cfgKey` holds for some live target and pool lists. -/
def IncBound (pid cfgKey : Pubkey) (epoch : UInt64) (c : Chain) : Prop :=
  ∃ targets pools, EpochCapState c pid cfgKey epoch targets pools

/-- `EpochCapState` reads only accounts owned by `pid`, and the clock. It survives any change that
    keeps the owner and data of those accounts and gives `pid` only all-zero new accounts. -/
private theorem epochCapState_outside {c c' : Chain} {pid cfgKey : Pubkey} {epoch : UInt64}
    {targets : List Pubkey} {pools : List (Pubkey × Pubkey)}
    (h : EpochCapState c pid cfgKey epoch targets pools) (env : outsideStep pid c c') :
    EpochCapState { c' with slot := c.slot } pid cfgKey epoch targets pools := by
  have hPid : pid ≠ systemProgId := h.1
  have keep : ∀ k, (c.accts k).isSome → (c.acctOrEmpty k).owner = pid →
      ∃ a', c'.accts k = some a' ∧ a'.owner = pid ∧ a'.data = (c.acctOrEmpty k).data := by
    intro k hS hO
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hS
    have hA : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
    rw [hA] at hO ⊢
    exact env.keeps ha hO
  have same : ∀ k, (c.accts k).isSome → (c.acctOrEmpty k).owner = pid →
      (c'.accts k).isSome ∧
        (({ c' with slot := c.slot } : Chain).acctOrEmpty k).owner = pid ∧
        (({ c' with slot := c.slot } : Chain).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    intro k hS hO
    obtain ⟨a', ha', hO', hD⟩ := keep k hS hO
    have hA : ({ c' with slot := c.slot } : Chain).acctOrEmpty k = a' := by
      simp [Chain.acctOrEmpty, ha']
    exact ⟨by rw [ha']; rfl, hA ▸ hO', hA ▸ hD⟩
  have back : ∀ k, (({ c' with slot := c.slot } : Chain).acctOrEmpty k).owner = pid →
      (c.acctOrEmpty k).owner = pid ∧
        (c.acctOrEmpty k).data = (({ c' with slot := c.slot } : Chain).acctOrEmpty k).data ∨
      ∀ i, i < (({ c' with slot := c.slot } : Chain).acctOrEmpty k).data.size →
        byteArrayRead (({ c' with slot := c.slot } : Chain).acctOrEmpty k).data i = 0 := by
    intro k hO
    cases hk : c'.accts k with
    | none =>
      have hSys : (({ c' with slot := c.slot } : Chain).acctOrEmpty k).owner = systemProgId := by
        simp [Chain.acctOrEmpty, hk]
        rfl
      exact absurd (hO.symm.trans hSys) hPid
    | some a' =>
      have hA : ({ c' with slot := c.slot } : Chain).acctOrEmpty k = a' := by
        simp [Chain.acctOrEmpty, hk]
      rw [hA] at hO ⊢
      rcases env.owned hk hO with ⟨a, ha, hOwn, hD⟩ | hz
      · have hA0 : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
        exact .inl ⟨hA0 ▸ hOwn, hA0 ▸ hD⟩
      · exact .inr hz
  have zeroMagic : ∀ d : ByteArray, (∀ i, i < d.size → byteArrayRead d i = 0) → 4 ≤ d.size →
      byteArrayReadU32 d 0 = 0 := by
    intro d hz h4
    unfold byteArrayReadU32
    rw [hz 0 (by omega), hz (0 + 1) (by omega), hz (0 + 2) (by omega), hz (0 + 3) (by omega)]
    rfl
  obtain ⟨_, hCfgS, hCfgO, hCfgSz, hMag, hLen, hInit, hW, hNd, hT, hTall, hSum, hNd1, hNd2, hP,
    hPall, hEarly, hNow, hCap⟩ := h
  obtain ⟨sCfg, sCfgO, sCfgD⟩ := same cfgKey hCfgS hCfgO
  have eCfg : cfgOf { c' with slot := c.slot } cfgKey = cfgOf c cfgKey := by
    unfold cfgOf; rw [sCfgD]
  have eTgt : ∀ tk ∈ targets, tgtOf { c' with slot := c.slot } tk = tgtOf c tk := by
    intro tk htk
    unfold tgtOf; rw [(same tk (hT tk htk).1 (hT tk htk).2.1).2.2]
  have ePool : ∀ tp ∈ pools, poolOf { c' with slot := c.slot } tp.2 = poolOf c tp.2 := by
    intro tp htp
    unfold poolOf; rw [(same tp.2 (hP tp htp).1 (hP tp htp).2.1).2.2]
  have eSum : (targets.map fun tk => tgtBound (tgtOf { c' with slot := c.slot } tk)) =
      targets.map fun tk => tgtBound (tgtOf c tk) :=
    List.map_congr_left fun tk htk => by rw [eTgt tk htk]
  have eCap : (pools.map fun tp => (poolOf { c' with slot := c.slot } tp.2).epochMintCap.toNat) =
      pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat :=
    List.map_congr_left fun tp htp => by rw [ePool tp htp]
  unfold EpochCapState
  dsimp only
  rw [eCfg, eSum, eCap]
  refine ⟨hPid, sCfg, sCfgO, by rw [sCfgD]; exact hCfgSz, hMag, hLen, hInit, hW, hNd, ?_, ?_, hSum,
    hNd1, hNd2, ?_, ?_, hEarly, ?_, hCap⟩
  · intro tk htk
    obtain ⟨hS, hO, hSz, hM, hC⟩ := hT tk htk
    obtain ⟨sS, sO, sD⟩ := same tk hS hO
    exact ⟨sS, sO, by rw [sD]; exact hSz, by rw [eTgt tk htk]; exact hM,
      by rw [eTgt tk htk]; exact hC⟩
  · intro tk hO hSz hM hC
    rcases back tk hO with ⟨hO0, hD⟩ | hz
    · have e : tgtOf { c' with slot := c.slot } tk = tgtOf c tk := by
        unfold tgtOf; rw [hD]
      exact hTall tk hO0 (by rw [hD]; exact hSz) (e ▸ hM) (e ▸ hC)
    · have h0 : (tgtOf { c' with slot := c.slot } tk).magic = 0 :=
        zeroMagic _ hz (by rw [hSz]; decide)
      rw [h0] at hM
      exact absurd hM (by decide)
  · intro tp htp
    obtain ⟨hS, hO, hSz, hM, hC, hE, hTg, hPda, hMint⟩ := hP tp htp
    obtain ⟨sS, sO, sD⟩ := same tp.2 hS hO
    rw [ePool tp htp]
    exact ⟨sS, sO, by rw [sD]; exact hSz, hM, hC, hE, hTg, hPda, hMint⟩
  · intro pk hO hSz hM hC hE
    rcases back pk hO with ⟨hO0, hD⟩ | hz
    · have e : poolOf { c' with slot := c.slot } pk = poolOf c pk := by
        unfold poolOf; rw [hD]
      rw [e] at hM hC hE ⊢
      exact hPall pk hO0 (by rw [hD]; exact hSz) hM hC hE
    · have h0 : (poolOf { c' with slot := c.slot } pk).magic = 0 :=
        zeroMagic _ hz (by rw [hSz]; decide)
      rw [h0] at hM
      exact absurd hM (by decide)
  · intro hGe hEq tp htp
    have hOld := hNow hGe hEq tp htp
    dsimp only at hOld ⊢
    rw [ePool tp htp]
    by_cases h0 : (poolOf c tp.2).epochMintCap.toNat = 0
    · exact ⟨fun h => absurd h0 (Nat.ne_of_gt h), h0 ▸ Nat.zero_le _⟩
    · have htk := hOld.1 (Nat.pos_of_ne_zero h0)
      rw [eTgt tp.1 htk]
      exact hOld

/-- `ProgramContract` of the Incentives module for configuration `cfgKey` and `epoch`. -/
def incContract (pid cfgKey : Pubkey) (epoch : UInt64) : ProgramContract incProgram pid where
  ops := incOps
  handler := incHandler
  route := fun op _ c ms sg ix hB hPos hOp => by
    rw [show incProgram.cpiHandler = defaultCpiHandler from rfl, serializeTxWithCpi_default,
      plainProgram_exec]
    exact dispatch_eq_of_opcode (opcodeInput_of_bounds hB op hPos hOp)
  Adm := fun c ms sg ix => LocalTxSetup c ms sg ix pid ∧ IncLive c ms
  closed := fun c ms sg ix adm h => by
    rw [plainProgram_ok]
    have hBad : ix.size = 0 ∨ 9 ≤ (byteArrayRead ix 0).toNat := h.imp_right fun hNot =>
      Nat.le_of_not_lt fun hlt =>
        hNot (List.mem_map.mpr ⟨_, List.mem_range.mpr hlt, UInt8.ofNat_toNat⟩)
    exact (unknownOpcodeRejects_proved c pid ms sg ix adm.1.bounds hBad).1
  Post := fun op c ms _ _ post => IncPost op c ms post
  step := fun _ hMem c ms sg ix adm hPos hOp ok => by
    rw [plainProgram_ok] at ok
    rw [plainProgram_run]
    exact inc_post hMem adm.1 adm.2 hPos hOp ok
  Inv := IncBound pid cfgKey epoch
  ledgerVC := fun _ _ c ms sg ix ⟨targets, pools, hSt⟩ adm _ _ _ _ => by
    rw [plainProgram_run]
    obtain ⟨targets', pools', hSt', _⟩ :=
      epochCapSumInv_proved.2.2.1 c pid cfgKey epoch targets pools ms sg ix hSt adm.1 adm.2
    exact ⟨targets', pools', hSt'⟩
  Genesis := fun c => ∃ c0 cfg mint tokProg rest sg ix,
    let ms : List TxAccMeta := cfg :: mint :: tokProg :: rest
    pid ≠ systemProgId ∧ LocalTxSetup c0 ms sg ix pid ∧ IncLive c0 ms ∧ 113 ≤ ix.size ∧
    byteArrayRead ix 0 = 0 ∧ incOk c0 pid ms sg ix = true ∧
    (∀ tk, (c0.acctOrEmpty tk).owner = pid →
      (c0.acctOrEmpty tk).data.size = IncentiveTarget.size.toNat →
      (tgtOf c0 tk).magic = INC_TARGET_MAGIC → (tgtOf c0 tk).cfg ≠ cfg.key) ∧
    (∀ pk, (c0.acctOrEmpty pk).owner = pid → (c0.acctOrEmpty pk).data.size = EpochPool.size.toNat →
      (poolOf c0 pk).magic = INC_POOL_MAGIC → (poolOf c0 pk).cfg ≠ cfg.key) ∧
    cfg.key = cfgKey ∧ c = runInc c0 pid ms sg ix
  genesis_inv := fun c ⟨c0, cfg, mint, tokProg, rest, sg, ix, hPid, S, live, hLen, hOp, ok, hT, hP,
      hKey, hc⟩ => by
    obtain ⟨targets, hSt⟩ := epochCapSumInv_proved.1 c0 pid cfg mint tokProg rest sg ix epoch
      hPid S live hLen hOp ok hT hP
    subst hc hKey
    exact ⟨targets, [], hSt⟩
  Env := outsideStep pid
  env_inv := fun c c' ⟨targets, pools, hSt⟩ env => by
    refine ⟨targets, pools, ?_⟩
    have hGe : c.slot.toNat ≤ c'.slot.toNat := by
      obtain ⟨_, _, hExt⟩ := env
      exact hExt.slotMono
    exact epochCapSumInv_proved.2.1 { c' with slot := c.slot } pid cfgKey epoch targets pools c'.slot
      (epochCapState_outside hSt env) hGe
  tick_inv := fun c slot ⟨targets, pools, hSt⟩ hGe =>
    ⟨targets, pools, epochCapSumInv_proved.2.1 c pid cfgKey epoch targets pools slot hSt hGe⟩
  footprint := incFootprint
  frameVC := fun op hMem c ms sg ix fp hFp adm hPos hOp ok k hk _ => by
    rw [plainProgram_ok] at ok
    rw [plainProgram_run]
    exact (inc_post hMem adm.1 adm.2 hPos hOp ok).1 fp hFp k hk

/-- **Mint cap**: across every contract trace from a successful `InitIncentives`, the epoch's pools
    have together recorded at most the epoch base mint, itself at most `terminalEpochMint`. A trace
    consists of Incentives transactions (`Adm`), clock advances, and instructions of other programs
    (`outsideStep`; see there for what is not covered). -/
theorem inc_cap_trace {pid cfgKey : Pubkey} {epoch : UInt64} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} {c0 cN : Chain} {tr : List LivenessEvent}
    (hGen : (incContract pid cfgKey epoch).Genesis c0)
    (h : ReachChain ((incContract pid cfgKey epoch).Step isOffCurve isProgPda allowed) c0 cN tr) :
    ∃ targets pools, EpochCapState cN pid cfgKey epoch targets pools ∧
      let cfg := cfgOf cN cfgKey
      let base := incBaseMint cfg.initEpochMint.toNat cfg.rampStep.toNat
        cfg.terminalEpochMint.toNat epoch.toNat
      (pools.map fun tp => (poolOf cN tp.2).totalMinted.toNat).sum ≤ base ∧
      base ≤ cfg.terminalEpochMint.toNat := by
  obtain ⟨targets, pools, hSt⟩ := (incContract pid cfgKey epoch).trace hGen h
  have hCap := epochCapSumInv_proved.2.2.2 cN pid cfgKey epoch targets pools hSt
  exact ⟨targets, pools, hSt, hCap.2.2.1, hCap.2.1⟩

/-- Cross-user frame: a successful `ClaimEpoch` changes only its pool, checkpoint, mint and
    destination token account. -/
theorem inc_claim_frame {pid cfgKey k : Pubkey} {epoch : UInt64} {c : Chain}
    {cfg pool chk owner mint destTok : TxAccMeta} {rest : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray}
    (adm : (incContract pid cfgKey epoch).Adm c
      (cfg :: pool :: chk :: owner :: mint :: destTok :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hk : k ∉ [pool.key, chk.key, mint.key, destTok.key]) (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (incProgram.run c pid (cfg :: pool :: chk :: owner :: mint :: destTok :: rest) sg ix).accts k =
      c.accts k :=
  (incContract pid cfgKey epoch).frame (op := 3) (fp := [pool.key, chk.key, mint.key, destTok.key])
    (show (3 : UInt8) ∈ incOps by decide) rfl adm hPos hOp hk live

/-! ### 3. Liveness: wait for the claim window, then claim -/

/-- Slot at which the claim window of `pool`'s epoch opens. -/
def claimOpen (cfg pool : Pubkey) (c : Chain) : Nat :=
  incClaimOpenSlot (cfgOf c cfg).genesisSlot.toNat (cfgOf c cfg).epochLenSlots.toNat
    (poolOf c pool).epoch.toNat

/-- `floor(epochScore * epochMintCap / totalScore)` of checkpoint `chk` in `pool`. -/
def claimPayout (pool chk : Pubkey) (c : Chain) : Nat :=
  (chkOf c chk).epochScore.toNat * (poolOf c pool).epochMintCap.toNat / (poolOf c pool).totalScore.toNat

/-- Premises of `Op3ClaimEpochForward`, all but the time lock. -/
structure ClaimReady (pid : Pubkey) (cfg pool chk owner mint destTok incAuth tokProg : TxAccMeta)
    (sg : List Pubkey) (c : Chain) : Prop where
  setup : LocalTxSetup c [cfg, pool, chk, owner, mint, destTok, incAuth, tokProg] sg ⟨#[3]⟩ pid
  live : IncLive c [cfg, pool, chk, owner, mint, destTok, incAuth, tokProg]
  writable : ∀ m ∈ [pool, chk, mint, destTok],
    metaIsWritable [cfg, pool, chk, owner, mint, destTok, incAuth, tokProg] m.key = true
  cfgAcct : (c.acctOrEmpty cfg.key).owner = pid ∧ (c.acctOrEmpty cfg.key).data.size = 208 ∧
    (cfgOf c cfg.key).magic = INC_CFG_MAGIC ∧ (cfgOf c cfg.key).mint = mint.key
  poolAcct : (c.acctOrEmpty pool.key).owner = pid ∧ (c.acctOrEmpty pool.key).data.size = 104 ∧
    (poolOf c pool.key).magic = INC_POOL_MAGIC ∧ (poolOf c pool.key).cfg = cfg.key ∧
    (poolOf c pool.key).target = (chkOf c chk.key).target
  chkAcct : (c.acctOrEmpty chk.key).owner = pid ∧ (c.acctOrEmpty chk.key).data.size = 160 ∧
    (chkOf c chk.key).magic = INC_CHK_MAGIC ∧ (chkOf c chk.key).cfg = cfg.key ∧
    (chkOf c chk.key).owner = owner.key ∧
    (chkOf c chk.key).lastEpoch = (poolOf c pool.key).epoch ∧ (chkOf c chk.key).hasClaimed = 0
  signed : owner.key ∈ sg
  token : tokProg.key = splTokenProgId
  noOverflow : (poolOf c pool.key).epoch.toNat * (cfgOf c cfg.key).epochLenSlots.toNat < 2 ^ 64 ∧
    (cfgOf c cfg.key).genesisSlot.toNat +
      (poolOf c pool.key).epoch.toNat * (cfgOf c cfg.key).epochLenSlots.toNat +
      (cfgOf c cfg.key).epochLenSlots.toNat + (cfgOf c cfg.key).epochLenSlots.toNat / 2 < 2 ^ 64
  amounts : 0 < (chkOf c chk.key).epochScore.toNat ∧ 0 < (poolOf c pool.key).totalScore.toNat ∧
    0 < (poolOf c pool.key).epochMintCap.toNat ∧
    (poolOf c pool.key).epochMintCap.toNat ≤ (cfgOf c cfg.key).terminalEpochMint.toNat ∧
    claimPayout pool.key chk.key c < 2 ^ 64 ∧
    (poolOf c pool.key).totalMinted.toNat + claimPayout pool.key chk.key c ≤
      (poolOf c pool.key).epochMintCap.toNat
  mintAcct : (c.acctOrEmpty mint.key).owner = splTokenProgId ∧
    (c.acctOrEmpty mint.key).data.size = 82 ∧ (c.acctOrEmpty mint.key).executable = false ∧
    splMintInit (c.acctOrEmpty mint.key) = 1 ∧ splMintAuthOpt (c.acctOrEmpty mint.key) = 1 ∧
    splMintAuth (c.acctOrEmpty mint.key) = incAuth.key ∧
    (splMintSupply (c.acctOrEmpty mint.key)).toNat + claimPayout pool.key chk.key c < 2 ^ 64
  destAcct : (c.acctOrEmpty destTok.key).owner = splTokenProgId ∧
    (c.acctOrEmpty destTok.key).data.size = 165 ∧ (c.acctOrEmpty destTok.key).executable = false ∧
    byteArrayRead (c.acctOrEmpty destTok.key).data 108 = 1 ∧
    byteArrayReadPubkey (c.acctOrEmpty destTok.key).data 0 = mint.key ∧
    (c.acctOrEmpty destTok.key).splAmount.toNat + claimPayout pool.key chk.key c < 2 ^ 64
  pda : pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg.key (cfgOf c cfg.key).pdaBump) (pubkeyToBytes pid) =
      pubkeyToBytes incAuth.key ∧ Ed25519.isOffCurveBytes (pubkeyToBytes incAuth.key) = true

/-- Exact effect of a claim: the checkpoint is spent and ledger, supply and destination each grow
    by the payout. -/
def Claimed (pool chk mint destTok : Pubkey) (c c' : Chain) : Prop :=
  (chkOf c' chk).hasClaimed = 1 ∧
  (poolOf c' pool).totalMinted.toNat = (poolOf c pool).totalMinted.toNat + claimPayout pool chk c ∧
  (splMintSupply (c'.acctOrEmpty mint)).toNat =
    (splMintSupply (c.acctOrEmpty mint)).toNat + claimPayout pool chk c ∧
  (c'.acctOrEmpty destTok).splAmount.toNat =
    (c.acctOrEmpty destTok).splAmount.toNat + claimPayout pool chk c

/-- From a settled, unclaimed checkpoint: advance the clock to the claim window if it is not yet
    open, then `ClaimEpoch` succeeds with the exact payout and the cap state is preserved. -/
theorem inc_wait_claim_liveness (pid cfgKey : Pubkey) (epoch : UInt64)
    (cfg pool chk owner mint destTok incAuth tokProg : TxAccMeta) (sg : List Pubkey)
    {isOffCurve : IsOffCurvePda} {isProgPda allowed : Pubkey → Prop}
    (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k) :
    let Ready := ClaimReady pid cfg pool chk owner mint destTok incAuth tokProg sg
    let K := incContract pid cfgKey epoch
    LivenessStage (K.Step isOffCurve isProgPda allowed) (fun c => Ready c ∧ K.Inv c)
      (fun c => True ∧ K.Inv c) (Claimed pool.key chk.key mint.key destTok.key) := by
  intro Ready K
  let goal : Chain → UInt64 := fun c =>
    if c.slot.toNat ≤ claimOpen cfg.key pool.key c then UInt64.ofNat (claimOpen cfg.key pool.key c)
    else c.slot
  have reached : ∀ c, Ready c → c.slot.toNat ≤ (goal c).toNat ∧
      claimOpen cfg.key pool.key c ≤ (goal c).toNat := fun c r => by
    have hNat : (UInt64.ofNat (claimOpen cfg.key pool.key c)).toNat =
        claimOpen cfg.key pool.key c := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt r.noOverflow.2
    by_cases h : c.slot.toNat ≤ claimOpen cfg.key pool.key c
    · rw [show goal c = UInt64.ofNat (claimOpen cfg.key pool.key c) from ite_eq_left h, hNat]
      exact ⟨h, Nat.le_refl _⟩
    · rw [show goal c = c.slot from ite_eq_right h]
      exact ⟨Nat.le_refl _, Nat.le_of_not_le h⟩
  refine K.liveness (P1 := fun c => Ready c ∧ claimOpen cfg.key pool.key c ≤ c.slot.toNat)
    (K.waitStage goal (fun c r => (reached c r).1) fun c r => ?_)
    (K.txStage (Rel := Claimed pool.key chk.key mint.key destTok.key)
      (fun _ => [cfg, pool, chk, owner, mint, destTok, incAuth, tokProg]) (fun _ => sg)
      (fun _ => ⟨#[3]⟩) fun c h => ?_)
    (fun _ _ _ _ _ _ hWait hClaim => by
      subst hWait
      exact hClaim)
  · exact ⟨{ r with setup := ⟨r.setup.sizes, r.setup.count, r.setup.packet, r.setup.keys⟩ },
      (reached c r).2⟩
  · obtain ⟨r, hOpen⟩ := h
    have hFwd := op3_claimEpochForward_proved c pid cfg pool chk owner mint destTok incAuth tokProg []
      sg ⟨#[3]⟩ r.setup r.live (by decide) rfl r.cfgAcct.1 r.cfgAcct.2.1 r.cfgAcct.2.2.1
      r.poolAcct.1 r.poolAcct.2.1 r.poolAcct.2.2.1 (r.writable pool (by simp)) r.chkAcct.1
      r.chkAcct.2.1 r.chkAcct.2.2.1 (r.writable chk (by simp)) r.signed r.token r.poolAcct.2.2.2.1
      r.poolAcct.2.2.2.2 r.chkAcct.2.2.2.1 r.chkAcct.2.2.2.2.1 r.cfgAcct.2.2.2 r.noOverflow.1
      r.noOverflow.2 hOpen r.chkAcct.2.2.2.2.2.1 r.chkAcct.2.2.2.2.2.2 r.amounts.1 r.amounts.2.1
      r.amounts.2.2.1 r.amounts.2.2.2.1 r.amounts.2.2.2.2.1 r.amounts.2.2.2.2.2
      (r.writable mint (by simp)) (r.writable destTok (by simp)) r.mintAcct.1 r.mintAcct.2.1
      r.mintAcct.2.2.1 r.destAcct.1 r.destAcct.2.1 r.destAcct.2.2.1 r.mintAcct.2.2.2.1
      r.mintAcct.2.2.2.2.1 r.mintAcct.2.2.2.2.2.1 r.destAcct.2.2.2.1 r.destAcct.2.2.2.2.1 r.pda.1
      r.pda.2 r.mintAcct.2.2.2.2.2.2 r.destAcct.2.2.2.2.2
    refine ⟨⟨r.setup, r.live⟩, hSign, ?_, trivial, ?_⟩
    · rw [plainProgram_ok]
      exact hFwd.1
    · rw [plainProgram_run]
      exact ⟨hFwd.2.1, hFwd.2.2.1, hFwd.2.2.2.1, hFwd.2.2.2.2.1⟩

/-! ### 4. Non-vacuity -/

private theorem mem_of_size {slot : UInt64} {accts : List ChainAcct} {k : Pubkey} {n : Nat}
    (hn : 0 < n) (h : ((WitnessAuto.mkChain slot accts).acctOrEmpty k).data.size = n) :
    ∃ a ∈ accts, (WitnessAuto.mkChain slot accts).acctOrEmpty k = a ∧ a.key = k := by
  cases hA : (WitnessAuto.mkChain slot accts).accts k with
  | none =>
    rw [show ((WitnessAuto.mkChain slot accts).acctOrEmpty k).data = ByteArray.empty by
      simp [Chain.acctOrEmpty, hA]] at h
    rw [← h] at hn
    exact absurd hn (by decide)
  | some a =>
    have hF : accts.find? (fun x => x.key == k) = some a := hA
    exact ⟨a, List.mem_of_find?_eq_some hF, by simp [Chain.acctOrEmpty, hA],
      by simpa using List.find?_some hF⟩

private theorem cOp0_no_account_of_size (tk : Pubkey) (n : Nat) (hn : n = 144 ∨ n = 104)
    (h : (cOp0.acctOrEmpty tk).data.size = n) : False := by
  have hAll : ∀ a ∈ [mkFreshAcct incCfgKey incPid IncentiveConfig.size.toNat, mkSplMintAcct],
      a.data.size ≠ 144 ∧ a.data.size ≠ 104 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    all_goals decide +kernel
  obtain ⟨a, ha, hEq, _⟩ := mem_of_size (by omega) h
  change (WitnessAuto.mkChain _ _).acctOrEmpty tk = a at hEq
  change ((WitnessAuto.mkChain _ _).acctOrEmpty tk).data.size = n at h
  rw [hEq] at h
  rcases hn with rfl | rfl
  · exact (hAll a ha).1 h
  · exact (hAll a ha).2 h

/-- The state after a concrete successful `InitIncentives` satisfies `Genesis` and `Inv`. -/
theorem inc_genesis_nonempty (epoch : UInt64) :
    let c := runInc cOp0 incPid msOp0 [incCfgKey] ixOp0
    (incContract incPid incCfgKey epoch).Genesis c ∧ (incContract incPid incCfgKey epoch).Inv c := by
  have ok : incOk cOp0 incPid msOp0 [incCfgKey] ixOp0 = true := by decide +kernel
  have gen : (incContract incPid incCfgKey epoch).Genesis
      (runInc cOp0 incPid msOp0 [incCfgKey] ixOp0) :=
    ⟨cOp0, ⟨incCfgKey, true⟩, ⟨incMintKey, false⟩, ⟨splTokenProgId, false⟩, [], [incCfgKey], ixOp0,
      by decide, mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide),
      live_of_mkChain _ _ _ (by decide), by decide, rfl, ok,
      fun tk _ h => (cOp0_no_account_of_size tk _ (.inl rfl) h).elim,
      fun pk _ h => (cOp0_no_account_of_size pk _ (.inr rfl) h).elim, rfl, rfl⟩
  exact ⟨gen, (incContract incPid incCfgKey epoch).genesis_inv _ gen⟩

private theorem fixture_pool_pda :
    tryFindPda (u32ToLeBytes TAG_INC_POOL ++ pubkeyToBytes incTargetKey ++ u64ToLeBytes 0)
      (pubkeyToBytes incPid) = some (pubkeyToBytes incPoolKey, 255) := by
  decide +kernel

/-- `EpochCapState` of epoch 0 on a fixture holding one open pool, once the epoch has passed. -/
private theorem fixture_capState (slot : UInt64) (accts : List ChainAcct) (targets : List Pubkey) :
    let c := WitnessAuto.mkChain slot accts
    (c.accts incCfgKey).isSome → (c.acctOrEmpty incCfgKey).owner = incPid →
    (c.acctOrEmpty incCfgKey).data.size = IncentiveConfig.size.toNat →
    (cfgOf c incCfgKey).magic = INC_CFG_MAGIC → 0 < (cfgOf c incCfgKey).epochLenSlots.toNat →
    (cfgOf c incCfgKey).initEpochMint.toNat ≤ (cfgOf c incCfgKey).terminalEpochMint.toNat →
    (cfgOf c incCfgKey).weightReserve.toNat ≤ BPS_DEN.toNat → targets.Nodup →
    (∀ tk ∈ targets, (c.accts tk).isSome ∧ (c.acctOrEmpty tk).owner = incPid ∧
      (c.acctOrEmpty tk).data.size = IncentiveTarget.size.toNat ∧
      (tgtOf c tk).magic = INC_TARGET_MAGIC ∧ (tgtOf c tk).cfg = incCfgKey) →
    (∀ a ∈ accts, a.data.size = IncentiveTarget.size.toNat → a.key ∈ targets) →
    (targets.map fun tk => tgtBound (tgtOf c tk)).sum ≤ (cfgOf c incCfgKey).weightReserve.toNat →
    (c.accts incPoolKey).isSome → (c.acctOrEmpty incPoolKey).owner = incPid →
    (c.acctOrEmpty incPoolKey).data.size = EpochPool.size.toNat →
    (poolOf c incPoolKey).magic = INC_POOL_MAGIC → (poolOf c incPoolKey).cfg = incCfgKey →
    (poolOf c incPoolKey).epoch = 0 → (poolOf c incPoolKey).target = incTargetKey →
    (poolOf c incPoolKey).totalMinted.toNat ≤ (poolOf c incPoolKey).epochMintCap.toNat →
    (∀ a ∈ accts, a.data.size = EpochPool.size.toNat → a.key = incPoolKey) →
    (cfgOf c incCfgKey).genesisSlot.toNat ≤ c.slot.toNat →
    0 < (c.slot.toNat - (cfgOf c incCfgKey).genesisSlot.toNat) /
      (cfgOf c incCfgKey).epochLenSlots.toNat →
    (poolOf c incPoolKey).epochMintCap.toNat ≤
      incBaseMint (cfgOf c incCfgKey).initEpochMint.toNat (cfgOf c incCfgKey).rampStep.toNat
        (cfgOf c incCfgKey).terminalEpochMint.toNat 0 →
    EpochCapState c incPid incCfgKey 0 targets [(incTargetKey, incPoolKey)] := by
  intro c h1 h2 h3 h4 h5 h6 h7 h8 h9 hTargets h11 p1 p2 p3 p4 p5 p6 p7 p8 hPools hGen hPast hCap
  refine ⟨by decide, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun tk _ hSz _ _ => ?_, h11,
    by simp, by simp, fun tp htp => ?_, fun pk _ hSz _ _ _ => ?_, fun h => ?_, fun _ h => ?_, ?_⟩
  · obtain ⟨a, ha, hEq, hKey⟩ := mem_of_size (by decide) hSz
    exact hKey ▸ hTargets a ha (hEq ▸ hSz)
  · cases List.mem_singleton.mp htp
    exact ⟨p1, p2, p3, p4, p5, p6, p7, isCanonicalIncPda_of_tryFind fixture_pool_pda, p8⟩
  · obtain ⟨a, ha, hEq, hKey⟩ := mem_of_size (by decide) hSz
    have hPk : pk = incPoolKey := hKey ▸ hPools a ha (hEq ▸ hSz)
    subst hPk
    rw [p7]
    exact List.mem_singleton_self _
  · rcases h with h | h
    · exact absurd h (Nat.not_lt.mpr hGen)
    · exact absurd h (Nat.not_lt_zero _)
  · rw [h] at hPast
    exact absurd hPast (Nat.lt_irrefl 0)
  · simpa using hCap

/-- `SubmitReceipt` succeeds from a state satisfying `Inv` of the same `incContract`. -/
theorem inc_submit_nonempty :
    let K := incContract incPid incCfgKey 0
    K.Inv cOp2 ∧ K.Adm cOp2 msOp2 [incOwnerKey] ⟨#[2, 0]⟩ ∧
      incProgram.ok cOp2 incPid msOp2 [incOwnerKey] ⟨#[2, 0]⟩ = true := by
  have ok : incOk cOp2 incPid msOp2 [incOwnerKey] ⟨#[2, 0]⟩ = true := by decide +kernel
  refine ⟨⟨[incTargetKey], [(incTargetKey, incPoolKey)], ?_⟩,
    ⟨mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide),
      live_of_mkChain _ _ _ (by decide)⟩, (plainProgram_ok _ _ _ _ _ _).trans ok⟩
  refine fixture_capState 110 _ [incTargetKey] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (fun tk htk => ?_) (fun a ha => ?_) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a ha => ?_) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · cases List.mem_singleton.mp htk
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem claim_capState :
    EpochCapState cOp3 incPid incCfgKey 0 [] [(incTargetKey, incPoolKey)] := by
  refine fixture_capState 120 _ [] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun _ h => by cases h) (fun a ha h => ?_) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun a ha => ?_)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have hNo : ∀ x ∈ [cfgStd, mkPoolAcct 0 500 1_000 0, mkChkAcct 0 0 110 500, mkSplMintAcct 0,
        mkSplTokAcct incDestTokKey incMintKey incOwnerKey 0],
        x.data.size ≠ IncentiveTarget.size.toNat := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
    exact absurd h (hNo a ha)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem claim_ready :
    ClaimReady incPid ⟨incCfgKey, false⟩ ⟨incPoolKey, true⟩ ⟨incChkKey, true⟩ ⟨incOwnerKey, false⟩
      ⟨incMintKey, true⟩ ⟨incDestTokKey, true⟩ ⟨incAuthKey, false⟩ ⟨splTokenProgId, false⟩
      [incOwnerKey] cOp3 :=
  { setup := mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
    live := live_of_mkChain _ _ _ (by decide)
    writable := by decide +kernel
    cfgAcct := by decide +kernel
    poolAcct := by decide +kernel
    chkAcct := by decide +kernel
    signed := by decide
    token := rfl
    noOverflow := by decide +kernel
    amounts := by decide +kernel
    mintAcct := by decide +kernel
    destAcct := by decide +kernel
    pda := by decide +kernel }

/-- One state satisfies `Inv`, the claim premises of `inc_wait_claim_liveness`, and admits a
    successful `ClaimEpoch` with a positive payout, all on the same `incContract`. -/
theorem inc_claim_nonempty :
    let K := incContract incPid incCfgKey 0
    K.Inv cOp3 ∧
      ClaimReady incPid ⟨incCfgKey, false⟩ ⟨incPoolKey, true⟩ ⟨incChkKey, true⟩ ⟨incOwnerKey, false⟩
        ⟨incMintKey, true⟩ ⟨incDestTokKey, true⟩ ⟨incAuthKey, false⟩ ⟨splTokenProgId, false⟩
        [incOwnerKey] cOp3 ∧
      incProgram.ok cOp3 incPid msOp3 [incOwnerKey] ⟨#[3]⟩ = true ∧
      0 < claimPayout incPoolKey incChkKey cOp3 := by
  have ok : incOk cOp3 incPid msOp3 [incOwnerKey] ⟨#[3]⟩ = true := by decide +kernel
  exact ⟨⟨_, _, claim_capState⟩, claim_ready, (plainProgram_ok _ _ _ _ _ _).trans ok,
    by decide +kernel⟩

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."

end Percolator.Audit
