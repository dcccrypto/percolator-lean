/-
  Percolator.Verify.T12LimitMatcher — **T12 (`LimitMatcher` Caller & Cross-Owner Grief Authentication)**:
  Directly verifies compiled `SolanaM` handlers in `Percolator/LimitMatcher.lean`:
    - `checkCallerIsPercolatorTradeWithMatcher_ok`: verifies canonical `Sysvar1nstructions`,
      top-level `Percolator::TradeWithMatcher` (`op = 23`), top-level `program_id = ctx.percolatorProg`,
      account 0 = `ctx.dex`, account 3 = `lpPfl`, and account 5 = `ctx`.
    - `limitMatcher_fillOrders_authenticates_lpPfl_and_caller`: every succeeding `LimitMatcher.handleFillOrders`
      authenticates `lpPfl` (owned by `ctx.percolatorProg`, same `dex`, SAME `owner`, bound to `ctx`)
      AND verifies the top-level `Sysvar1nstructions` caller!
    - `limitMatcher_cross_owner_grief_impossible`: if an attacker binds their own portfolio
      (`lpPfl.owner ≠ ctx.owner`) to a victim's `LimitMatcher` `ctx`, `handleFillOrders` CANNOT succeed.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.LimitMatcher

namespace Percolator.Verify.T12

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Input
open Percolator
open Percolator.LimitMatcher
open Percolator.Verify

/-- Canonical `Sysvar1nstructions1111111111111111111111111` pubkey. -/
def sysvarInstructionsId : Pubkey :=
  { w0 := SYSVAR_IX_W0, w1 := SYSVAR_IX_W1, w2 := SYSVAR_IX_W2, w3 := SYSVAR_IX_W3 }

private theorem pureM_isWritable (acc : AccountView) : PureM (AccountView.isWritable acc) :=
  fun _ _ _ h => by
    unfold AccountView.isWritable at h
    rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, h1, k1⟩
    rcases do_rawReadU8_ok h1 with ⟨_, rfl⟩
    exact ((do_pure_ok_iff ..).mp k1).2

/-- **T12A (`checkCallerIsPercolatorTradeWithMatcher_ok`)**:
    Directly on compiled `LimitMatcher.checkCallerIsPercolatorTradeWithMatcher`:
    100% pure (leaves `SvmState` unchanged) and proves `sysvarAcc` is canonical `Sysvar1nstructions`
    whose currently executing top-level instruction has:
      - account 0 (`p + 3`)   = `dexPtr`,
      - account 3 (`p + 102`) = `lpPfl.key`,
      - account 5 (`p + 168`) = `ctx.key`,
      - program_id (`p + 2 + accBytes`) = `percolatorProgPtr`,
      - dataLen (`p + 34 + accBytes`) ≥ 20,
      - opcode (`p + 36 + accBytes`) = `IxOp.tradeWithMatcher` (`23`). -/
theorem checkCallerIsPercolatorTradeWithMatcher_ok
    {ctx sysvarAcc lpPfl : AccountView} {percolatorProgPtr dexPtr : Ptr} {s s' : SvmState}
    (h : LimitMatcher.checkCallerIsPercolatorTradeWithMatcher ctx sysvarAcc lpPfl percolatorProgPtr dexPtr s = .ok () s') :
    let sysLen   := s.readU64 (sysvarAcc + ABI.accDataLenOffset)
    let sysData  := AccountView.dataPtr sysvarAcc
    let curIdx   := (s.readU16 (sysData + (sysLen - 2))).toUInt64
    let ixStart  := (s.readU16 (sysData + (2 + curIdx * 2))).toUInt64
    let p        := sysData + ixStart
    let numAccs  := (s.readU16 (p + 0)).toUInt64
    let accBytes := numAccs * 33
    s' = s ∧
    accKey s sysvarAcc = sysvarInstructionsId ∧
    8 ≤ numAccs.toNat ∧ numAccs.toNat ≤ 64 ∧
    readPubkey s (p + 3) = readPubkey s dexPtr ∧
    readPubkey s (p + 102) = accKey s lpPfl ∧
    readPubkey s (p + 168) = accKey s ctx ∧
    readPubkey s (p + 2 + accBytes) = readPubkey s percolatorProgPtr ∧
    20 ≤ (s.readU16 (p + (34 + accBytes))).toUInt64.toNat ∧
    s.readU8 (p + (36 + accBytes)) = IxOp.tradeWithMatcher := by
  unfold LimitMatcher.checkCallerIsPercolatorTradeWithMatcher AccountView.dataLen at h
  -- 4 words of `sysvarAcc.keyPtr`
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hW0, h⟩; rcases do_readU64_ok hW0 with ⟨rfl, hS1⟩; subst s1
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hW1, h⟩; rcases do_readU64_ok hW1 with ⟨rfl, hS1⟩; subst s1
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hW2, h⟩; rcases do_readU64_ok hW2 with ⟨rfl, hS1⟩; subst s1
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hW3, h⟩; rcases do_readU64_ok hW3 with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at h; rcases h with ⟨hSysKeyB, h⟩
  -- `sysLen`, `numIxs`, `curIdx`, `ixStart`, `numAccs`
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hSL, h⟩; rcases do_rawReadU64_ok hSL with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hNI, h⟩; rcases do_readU16_ok hNI with ⟨rfl, hS1⟩; subst s1
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hCI, h⟩; rcases do_readU16_ok hCI with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hIS, h⟩; rcases do_readU16_ok hIS with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hNA, h⟩; rcases do_readU16_ok hNA with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at h; rcases h with ⟨hNumAccsB, h⟩
  rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
  -- 4 pubkey checks: dex @ p+3, lpPfl @ p+102, ctx @ p+168, percProg @ p+2+accBytes
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hPk0, h⟩; rcases (pubkeyEq_ok_iff ..).mp hPk0 with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at h; rcases h with ⟨hDexB, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hPk3, h⟩; rcases (pubkeyEq_ok_iff ..).mp hPk3 with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at h; rcases h with ⟨hLpB, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hPk5, h⟩; rcases (pubkeyEq_ok_iff ..).mp hPk5 with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at h; rcases h with ⟨hCtxB, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hPkP, h⟩; rcases (pubkeyEq_ok_iff ..).mp hPkP with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at h; rcases h with ⟨hProgB, h⟩
  -- `topDataLen >= 20`, `topOp == IxOp.tradeWithMatcher`
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hDL, h⟩; rcases do_readU16_ok hDL with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at h; rcases h with ⟨hTopLenB, h⟩
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hOp, h⟩; rcases do_readU8_ok hOp with ⟨rfl, hS1⟩; subst s1
  rcases (do_require_ok_iff ..).mp h with ⟨hTopOpB, hEqS⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSysKeyB hNumAccsB hTopLenB hTopOpB
  rcases hSysKeyB with ⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩
  rw [u64_add_0] at hw0
  have hSysKey : accKey s sysvarAcc = sysvarInstructionsId := by
    unfold accKey readPubkey sysvarInstructionsId
    rw [hw0, hw1, hw2, hw3]
  exact ⟨hEqS, hSysKey,
    UInt64.le_iff_toNat_le.mp hNumAccsB.1, UInt64.le_iff_toNat_le.mp hNumAccsB.2,
    of_decide_eq_true hDexB, of_decide_eq_true hLpB, of_decide_eq_true hCtxB, of_decide_eq_true hProgB,
    UInt64.le_iff_toNat_le.mp hTopLenB, hTopOpB⟩

/-- **T12B (`limitMatcher_fillOrders_authenticates_lpPfl_and_caller`)**:
    Directly on compiled `LimitMatcher.handleFillOrders`:
    EVERY succeeding `Op 2 (FillOrders)` unpacks 3 non-duplicated accounts `(ctx, sysvarIx, lpPfl)`
    via `parseStrict3` and proves:
      1. `lpPfl` is owned by `ctx.percolatorProg` with `dataLen = PflOff.size` and `magic = MAGIC_PORTFOLIO`,
      2. `lpPfl.dex = ctx.dex`,
      3. `lpPfl.owner = ctx.owner` (blocks third-party cross-portfolio grief-drain!),
      4. `lpPfl.matcherCtx = ctx.key`,
      5. `sysvarIx` is canonical `Sysvar1nstructions` whose active top-level instruction is
         `Percolator::TradeWithMatcher` (`op = 23`) targeting `ctx.percolatorProg`,
         account 0 = `ctx.dex`, account 3 = `lpPfl`, and account 5 = `ctx`! -/
theorem limitMatcher_fillOrders_authenticates_lpPfl_and_caller {input : Ptr} {s s' : SvmState}
    (h : LimitMatcher.handleFillOrders input s = .ok () s') :
    ∃ (ctx sysvarIx lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, sysvarIx, lpPfl, ix, progId) s ∧
      accOwner s ctx = readPubkey s progId ∧
      s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
      s.readU32 (AccountView.dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
      s.readU8 (AccountView.dataPtr ctx + BookOff.paused) = 0 ∧
      accOwner s lpPfl = readPubkey s (AccountView.dataPtr ctx + BookOff.percolatorProg) ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.dex) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.dex) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.owner) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.owner) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) = accKey s ctx ∧
      (let sysLen   := s.readU64 (sysvarIx + ABI.accDataLenOffset)
       let sysData  := AccountView.dataPtr sysvarIx
       let curIdx   := (s.readU16 (sysData + (sysLen - 2))).toUInt64
       let ixStart  := (s.readU16 (sysData + (2 + curIdx * 2))).toUInt64
       let p        := sysData + ixStart
       let numAccs  := (s.readU16 (p + 0)).toUInt64
       let accBytes := numAccs * 33
       accKey s sysvarIx = sysvarInstructionsId ∧
       readPubkey s (p + 3) = readPubkey s (AccountView.dataPtr ctx + BookOff.dex) ∧
       readPubkey s (p + 102) = accKey s lpPfl ∧
       readPubkey s (p + 168) = accKey s ctx ∧
       readPubkey s (p + 2 + accBytes) = readPubkey s (AccountView.dataPtr ctx + BookOff.percolatorProg) ∧
       s.readU8 (p + (36 + accBytes)) = IxOp.tradeWithMatcher) := by
  unfold LimitMatcher.handleFillOrders at h
  rcases (do_bind_pure_ok_iff (PureM.parseStrict3 input PErr.aliasedAccounts) ..).mp h with
    ⟨⟨ctx, sysvarIx, lpPfl, ix, progId⟩, hP, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (pureM_isWritable ctx)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  -- `ctx` owner, dataLen, magic, paused:
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hCtxO, k⟩; rcases (pubkeyEq_ok_iff ..).mp hCtxO with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at k; rcases k with ⟨hCtxOB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hCtxL, k⟩; unfold AccountView.dataLen at hCtxL; rcases do_rawReadU64_ok hCtxL with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at k; rcases k with ⟨hCtxLB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hCtxM, k⟩; rcases do_readU32_ok hCtxM with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at k; rcases k with ⟨hCtxMB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hCtxP, k⟩; rcases do_readU8_ok hCtxP with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at k; rcases k with ⟨hCtxPB, k⟩
  -- `lpPfl` owner, dataLen, magic, dex, owner, matcherCtx:
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hLpO, k⟩; rcases (pubkeyEq_ok_iff ..).mp hLpO with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at k; rcases k with ⟨hLpOB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hLpL, k⟩; unfold AccountView.dataLen at hLpL; rcases do_rawReadU64_ok hLpL with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at k; rcases k with ⟨hLpLB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hLpM, k⟩; rcases do_readU32_ok hLpM with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at k; rcases k with ⟨hLpMB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hLpDex, k⟩; rcases (pubkeyEq_ok_iff ..).mp hLpDex with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at k; rcases k with ⟨hLpDexB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hLpOwn, k⟩; rcases (pubkeyEq_ok_iff ..).mp hLpOwn with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at k; rcases k with ⟨hLpOwnB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hLpMc, k⟩; rcases (pubkeyEq_ok_iff ..).mp hLpMc with ⟨rfl, hS1⟩; subst s1
  rw [do_require_bind_ok] at k; rcases k with ⟨hLpMcB, k⟩
  -- `checkCallerIsPercolatorTradeWithMatcher`:
  rw [do_bind_ok_iff] at k; rcases k with ⟨⟨⟩, s1, hCaller, _⟩
  have ⟨hS1, hSysKey, _, _, hTopDex, hTopLp, hTopCtx, hTopProg, _, hTopOp⟩ :=
    checkCallerIsPercolatorTradeWithMatcher_ok hCaller
  exact ⟨ctx, sysvarIx, lpPfl, ix, progId, hP,
    of_decide_eq_true hCtxOB, beq_iff_eq.mp hCtxLB, beq_iff_eq.mp hCtxMB, beq_iff_eq.mp hCtxPB,
    of_decide_eq_true hLpOB, beq_iff_eq.mp hLpLB, beq_iff_eq.mp hLpMB,
    of_decide_eq_true hLpDexB, of_decide_eq_true hLpOwnB, of_decide_eq_true hLpMcB,
    hSysKey, hTopDex, hTopLp, hTopCtx, hTopProg, hTopOp⟩

/-- **T12C (`limitMatcher_cross_owner_grief_impossible`)**:
    Direct corollary of `limitMatcher_fillOrders_authenticates_lpPfl_and_caller`:
    if an attacker binds their own portfolio (`lpPfl.owner ≠ ctx.owner`) to a victim's
    `LimitMatcher` `ctx`, `LimitMatcher.handleFillOrders` CANNOT succeed (`.ok () s'` is impossible)! -/
theorem limitMatcher_cross_owner_grief_impossible
    {input : Ptr} {ctx sysvarIx lpPfl : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (hParse : parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, sysvarIx, lpPfl, ix, progId) s)
    (hOwnerNe : readPubkey s (AccountView.dataPtr lpPfl + PflOff.owner) ≠
                readPubkey s (AccountView.dataPtr ctx + BookOff.owner))
    (s' : SvmState) :
    LimitMatcher.handleFillOrders input s ≠ .ok () s' := by
  intro hOk
  obtain ⟨ctx', sysvarIx', lpPfl', ix', progId', hParse', _, _, _, _, _, _, _, _, hOwnEq, _⟩ :=
    limitMatcher_fillOrders_authenticates_lpPfl_and_caller hOk
  rw [hParse] at hParse'
  injection hParse' with hTup _
  rcases Prod.mk.inj hTup with ⟨hC, hRest⟩
  rcases Prod.mk.inj hRest with ⟨_, hRest2⟩
  rcases Prod.mk.inj hRest2 with ⟨hL, _⟩
  rw [← hC, ← hL] at hOwnEq
  exact hOwnerNe hOwnEq

end Percolator.Verify.T12
