import Percolator.Core.Impl.Core
import LeanSVM.Svm.DeclExt

/-!
# Percolator.Core.Impl.SimpleOpsDsl
Declarative `#128` DSL specifications compiled directly into `Percolator.Core.SimpleOps`:
`initPortfolioHandler` (Op 5), `resolveMarketHandler` (Op 16), `closeAccountHandler` (Op 19).
-/
namespace Percolator.Core.Impl
open LeanSVM LeanSVM.Svm.DeclExt LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBranch Percolator

/-- Word list & `zeroWrites` for zeroing `n` 8-byte words via `@[noinline] CPI.zeroWords`. -/
def zeroWordList : Nat → UInt64 → Contract.Words
  | 0, _ => []
  | n + 1, off => (off, 0) :: zeroWordList n (off + 8)
theorem zeroWords_bind_eq (p : Ptr) (done : SolanaM Unit) :
    ∀ (n : Nat) (off : UInt64), n < UInt64.size →
    (LeanSVM.CPI.zeroWords p off (UInt64.ofNat n) >>= fun _ => done) =
      wordStores p (zeroWordList n off) done
  | 0, _, _ => funext fun s => by
    show SolanaM.bind (LeanSVM.CPI.zeroWords p _ 0) _ s = done s
    rw [LeanSVM.CPI.zeroWords.eq_def]
    rfl
  | n + 1, off, hn => funext fun s => by
    have hNe : (UInt64.ofNat (n + 1) == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
      have hNat := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat_of_lt' hn] at hNat
      exact Nat.succ_ne_zero n hNat
    have hGe : (1 : UInt64) ≤ UInt64.ofNat (n + 1) := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hn]
      exact Nat.succ_pos n
    have hSub : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_sub_of_le _ _ hGe, UInt64.toNat_ofNat_of_lt' hn,
        UInt64.toNat_ofNat_of_lt' (by omega)]
      rfl)
    have hStep : (LeanSVM.CPI.zeroWords p off (UInt64.ofNat (n + 1)) >>= fun _ => done) s =
        (storeU64 p off 0 >>= fun _ =>
          LeanSVM.CPI.zeroWords p (off + 8) (UInt64.ofNat n) >>= fun _ => done) s := by
      change SolanaM.bind (LeanSVM.CPI.zeroWords p off (UInt64.ofNat (n + 1))) (fun _ => done) s = _
      rw [LeanSVM.CPI.zeroWords.eq_def]
      simp only [hNe, Bool.false_eq_true, ↓reduceDIte, hSub, Bind.bind, SolanaM.bind]
      cases storeU64 p off 0 s with
      | ok _ _ => rfl
      | err _ _ => rfl
    rw [hStep, zeroWords_bind_eq p done n (off + 8) (by omega)]
    rfl
@[inline] def zeroWrites (n : Nat) (hn : n < UInt64.size := by decide) (next : LeanSVM.Writes) :
    LeanSVM.Writes :=
  ⟨zeroWordList n 0 ++ next.words,
   fun p done => LeanSVM.CPI.zeroWords p 0 (UInt64.ofNat n) >>= fun _ => next.emit p done,
   fun p done => by rw [next.valid, zeroWords_bind_eq p _ n 0 hn, wordStores_append]⟩
@[inline] def readFieldKey {ι : Type} {l : Nat} (i : ι) (off : UInt64) : Query ι l Pubkey := do
  return ⟨← Query.word i off, ← Query.word i (off + 8), ← Query.word i (off + 16), ← Query.word i (off + 24)⟩
@[inline] def checkLegsFlatQuery {ι : Type} {l : Nat} (i : ι) : Nat → Query ι l Unit
  | 0 => Pure.pure ()
  | n + 1 => do
    let base := PortfolioHeader.size + UInt64.ofNat n * Leg.size
    Query.check ((← Query.byte i (base + Leg.activeOff)) == 0 &&
      (← Query.byte i (base + Leg.sideOff)) == SIDE_FLAT) PErr.nonzeroState
    checkLegsFlatQuery i n
abbrev maxLegsNat : Nat := 8
/-- `rfl`-unrolling conditional `Query` combinator (`if` inside `Query.mk` so `unroll_handler`
    eliminates `Query.Cursor` before sBPF lowering, unlike `DslCloseSilent.condQuery`). -/
@[inline] def condQuery {ι α : Type} {l : Nat} (c : Bool) (qT qF : Query ι l α) : Query ι l α :=
  ⟨fun p => if c then qT.run p else qF.run p, fun x => if c then qT.eval x else qF.eval x,
   fun x => if c then qT.bounded x else qF.bounded x, fun h b => by
     cases c
     · exact qF.valid h b
     · exact qT.valid h b⟩
@[inline] def simpleDexSpec {ι : Type} (wr : Bool) : AccountSpec ι :=
  { writable := wr, owner := .program, minSize := Dex.size,
    tag := some (Dex.magicOff, MAGIC_DEX), errTag := PErr.invalidMagic }
@[inline] def freshPflSpec {ι : Type} : AccountSpec ι :=
  { writable := true, owner := .program, minSize := PflOff.size,
    tag := some (PortfolioHeader.magicOff, 0), errTag := Err.accountAlreadyInitialized }

/-- Op 5 (`IxOp.initPortfolio`): initialize a fresh portfolio account with zeroed header and legs. -/
@[inline] def initPortfolioHandler : VerifiedHandlerEv (Fin 3) 1 (Pubkey × Pubkey) (Pubkey × Pubkey) where
  target := 1
  specs := [(0, simpleDexSpec false), (1, freshPflSpec), (2, signerSpec)]
  read := do
    Query.check ((← Query.size 0) == Dex.size) Err.invalidAccountData
    Query.check ((← Query.size 1) == PflOff.size) Err.invalidAccountData
    return (← readKey 0, ← readKey 2)
  compute := fun r _ => Pure.pure r
  fields := fun _ _ r => zeroWrites (PflOff.size.toNat / 8) (by decide)
    (Writes.nil |> putPubkey PortfolioHeader.ownerOff r.2
      |> putPubkey PortfolioHeader.dexOff r.1 |>.put PortfolioHeader.magicOff MAGIC_PORTFOLIO.toUInt64)

/-- Bucket/input/output tuples for Op 16 (`IxOp.resolveMarket`). -/
abbrev Bucket4 := UInt64 × UInt64 × UInt64 × UInt64
abbrev ResolveRead := UInt64 × UInt64 × UInt64 × Bucket4 × Bucket4 × Bool × Bool × Bool
abbrev ResolveOut := UInt64 × UInt64 × Bucket4 × Bucket4

/-- Op 16 (`IxOp.resolveMarket`): transition a flat wind-down market to `STATUS_RESOLVED` and sweep dust. -/
@[inline] def resolveMarketHandler : VerifiedHandlerNEv 2 (Fin 2) 1 ResolveRead ResolveOut :=
  VerifiedHandlerNEv.mk2 0 1 [(0, simpleDexSpec true), (1, marketSpec)] [(0, 1)]
    (read := do
      Query.check ((← Query.size 0) == Dex.size) Err.invalidAccountData
      Query.check ((← Query.size 1) == Market.size) Err.invalidAccountData
      Query.check (← Query.same (.field 1 Market.dexOff) (.account 0)) PErr.dexMismatch
      Query.check ((← Query.byte 1 Market.statusOff) == STATUS_WINDDOWN) PErr.invalidStatus
      Query.check ((← Query.word 1 Market.oiLongOff) == 0 && (← Query.word 1 Market.oiShortOff) == 0 &&
        (← Query.word 1 Market.rawBasisLongOff) == 0 && (← Query.word 1 Market.rawBasisShortOff) == 0 &&
        (← Query.word 1 Market.activeLegsOff) == 0) PErr.nonzeroOi
      let w0 ← Query.word 1 Market.magicOff
      let rPool ← Query.word 1 Market.realizedPoolOff
      let totPnl ← Query.word 1 Market.totalPosPnlOff
      let mb : Bucket4 := (rPool, ← Query.word 1 Market.insuranceOff,
        ← Query.word 1 Market.bufferOff, ← Query.word 1 Market.rewardAccruedOff)
      let db : Bucket4 := (← Query.word 0 Dex.totalResidualOff, ← Query.word 0 Dex.totalInsuranceOff,
        ← Query.word 0 Dex.totalBufferOff, ← Query.word 0 Dex.totalRewardsOff)
      return (w0, rPool, totPnl, mb, db,
        !DslArith.pubkeyEq4 (← readFieldKey 1 Market.insuranceAuthOff) Pubkey.zero,
        !DslArith.pubkeyEq4 (← readFieldKey 1 Market.rewardRecipientOff) Pubkey.zero,
        !DslArith.pubkeyEq4 (← readFieldKey 1 Market.bufferAuthOff) Pubkey.zero))
    (compute := fun (w0, rPool, totPnl, (_, ins, buf, rew), (tRes, tIns, tBuf, tRew),
        hasIns, hasRew, hasBuf) _ => do
      let shift : UInt64 := Market.statusOff * 8
      let w0' := (w0 &&& ~~~((0xFF : UInt64) <<< shift)) ||| (STATUS_RESOLVED.toUInt64 <<< shift)
      let resNum := if rPool < totPnl then rPool else totPnl
      let sweep := totPnl == 0
      let dust := if sweep then rPool else 0
      let tRes1 ← Scalar.sub tRes dust
      let toIns1 := if hasIns || !hasRew then dust else 0
      let toRew1 := if !hasIns && hasRew then dust else 0
      let ins1 ← Scalar.add ins toIns1
      let tIns1 ← Scalar.add tIns toIns1
      let rew1 ← Scalar.add rew toRew1
      let tRew1 ← Scalar.add tRew toRew1
      let oIns := if sweep && !hasIns && hasRew then ins1 else 0
      let ins2 := if oIns > 0 then 0 else ins1
      let tIns2 ← Scalar.sub tIns1 oIns
      let rew2 ← Scalar.add rew1 oIns
      let tRew2 ← Scalar.add tRew1 oIns
      let oBuf := if sweep && !hasBuf && (hasRew || hasIns) then buf else 0
      let buf3 := if oBuf > 0 then 0 else buf
      let tBuf3 ← Scalar.sub tBuf oBuf
      let bufRew := if hasRew then oBuf else 0
      let bufIns := if !hasRew && hasIns then oBuf else 0
      let rew3 ← Scalar.add rew2 bufRew
      let tRew3 ← Scalar.add tRew2 bufRew
      let ins3 ← Scalar.add ins2 bufIns
      let tIns3 ← Scalar.add tIns2 bufIns
      return (w0', resNum, (if sweep then 0 else rPool, ins3, buf3, rew3), (tRes1, tIns3, tBuf3, tRew3)))
    (f₁ := fun _ _ (_, _, _, (tRes, tIns, tBuf, tRew)) => Writes.nil
      |>.put Dex.totalRewardsOff tRew |>.put Dex.totalBufferOff tBuf
      |>.put Dex.totalInsuranceOff tIns |>.put Dex.totalResidualOff tRes)
    (f₂ := fun (_, _, totPnl, _) _ (w0', resNum, (rP, ins, buf, rew), _) => Writes.nil
      |>.put Market.rewardAccruedOff rew |>.put Market.bufferOff buf |>.put Market.insuranceOff ins
      |>.put Market.realizedPoolOff rP |>.put Market.insFrontedOff 0
      |>.put Market.resolvedDenOff totPnl |>.put Market.resolvedNumOff resNum |>.put Market.magicOff w0')
    (errAlias := PErr.aliasedAccounts)

/-- Op 19 (`IxOp.closeAccount`): silently tombstone empty portfolio/resolved market and drain
    lamports to `dest` with ZERO `sol_log_64` syscalls (`#35` `VerifiedCloseHandlerSilent`). -/
@[inline] def closeAccountHandler : VerifiedCloseHandlerSilent (Fin 3) 1 Bool Unit where
  target := 0
  dest := 2
  specs := [(0, { writable := true, owner := .program, minSize := Market.size }),
            (1, signerSpec), (2, { writable := true })]
  distinct := [(0, 2)]
  errAlias := PErr.aliasedAccounts
  read := do
    let dlen ← Query.size 0
    Query.check (dlen == PflOff.size || dlen == Market.size) Err.invalidAccountData
    let magic ← Query.tag 0 PortfolioHeader.magicOff
    Impl.condQuery (magic == MAGIC_PORTFOLIO) (do
      Query.check (dlen == PflOff.size) Err.invalidAccountData
      Query.check (← Query.same (.field 0 PortfolioHeader.ownerOff) (.account 1)) PErr.ownerMismatch
      Query.check ((← Query.word 0 PortfolioHeader.capitalOff) == 0 &&
        (← Query.word 0 PortfolioHeader.totalLockedMmOff) == 0 &&
        (← Query.word 0 PortfolioHeader.totalMmOff) == 0 &&
        (← Query.word 0 PortfolioHeader.totalImOff) == 0) PErr.nonzeroState
      checkLegsFlatQuery 0 maxLegsNat
      return true) (Impl.condQuery (magic == MAGIC_MARKET) (do
      Query.check (dlen == Market.size) Err.invalidAccountData
      Query.check ((← Query.byte 0 Market.statusOff) == STATUS_RESOLVED) PErr.invalidStatus
      Query.check ((← Query.word 0 Market.oiLongOff) == 0 && (← Query.word 0 Market.oiShortOff) == 0 &&
        (← Query.word 0 Market.rawBasisLongOff) == 0 && (← Query.word 0 Market.rawBasisShortOff) == 0 &&
        (← Query.word 0 Market.insuranceOff) == 0 && (← Query.word 0 Market.insFrontedOff) == 0 &&
        (← Query.word 0 Market.bufferOff) == 0 && (← Query.word 0 Market.realizedPoolOff) == 0 &&
        (← Query.word 0 Market.rewardAccruedOff) == 0 && (← Query.word 0 Market.activeLegsOff) == 0 &&
        (← Query.word 0 Market.totalPosPnlOff) == 0) PErr.nonzeroState
      return false) (do
      Query.check false PErr.invalidMagic
      return false))
  compute := fun _ _ => Pure.pure ()
  fields := fun isPfl _ _ => condWrites isPfl
    (zeroWrites (PflOff.size.toNat / 8) (by decide)
      (Writes.nil.put PortfolioHeader.magicOff MAGIC_CLOSED.toUInt64))
    (zeroWrites (Market.size.toNat / 8) (by decide)
      (Writes.nil.put PortfolioHeader.magicOff MAGIC_CLOSED.toUInt64))

end Percolator.Core.Impl
