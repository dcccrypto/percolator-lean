import Percolator.Audit.ProgramInstancesMatchers
import Percolator.Matchers.Proofs.MatcherNV

/-!
# Percolator.Audit.ProgramInstancesMatchersWitness

A worked PropAMM trace through `outsideStep`: after `InitPropAmm` a System instruction moves lamports
from a wallet to the context account; a quote then succeeds.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslLiveness LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Matchers.Impl Percolator.Matchers.Audit Percolator.Matchers.Abi
open Percolator.Matchers.Proofs

private def initIx : ByteArray := initPropIx 0 50 20 500 7
private def quoteIx : ByteArray := quotePropIx1 42 0 1 0 7 300 0 1_000_000 500
private abbrev payerKey : Pubkey := ⟨209, 210, 211, 212⟩
private def payer : ChainAcct := ⟨payerKey, systemProgId, 5000, ByteArray.empty, false⟩
private def startChain : Chain := WitnessAuto.mkChain 10 [mkFreshPropCtx, mkOtherAcct, payer]
private def initedChain : Chain :=
  runMatcher startChain mPid mInitMetas [mCtxKey, mOwnerKey] initIx

/-- The effect of a System transfer of 1000 lamports from the wallet to the context account. -/
private def pay (k : Pubkey) (a : ChainAcct) : ChainAcct :=
  if k = mCtxKey then { a with lamports := a.lamports + 1000 }
  else if k = payerKey then { a with lamports := a.lamports - 1000 } else a

private def paidChain : Chain :=
  { initedChain with
    accts := fun k => (initedChain.accts k).map (pay k)
    keysConsistent := fun k a h => by
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      have := initedChain.keysConsistent k b hb
      unfold pay
      split
      · exact this
      · split <;> exact this }

private theorem paid_at {k : Pubkey} {a : ChainAcct} (h : initedChain.accts k = some a) :
    paidChain.accts k = some (pay k a) := by
  change (initedChain.accts k).map _ = _
  rw [h]
  rfl

private theorem inited_lamports : (initedChain.acctOrEmpty mCtxKey).lamports = 1 ∧
    (initedChain.acctOrEmpty payerKey).lamports = 5000 ∧
    (initedChain.acctOrEmpty payerKey).owner = systemProgId := by decide +kernel

private theorem paid_instruction : AgaveExternalIxStep systemProgId (fun _ => False)
    (fun _ => False) (fun _ => True) initedChain paidChain := by
  refine ⟨Nat.le_refl _, fun k a ha hNe => ?_, fun target k a' _ hOld hPost hOwn => ?_,
    fun h => absurd h (by decide)⟩
  · have hPayer : k ≠ payerKey := fun hk => hNe (by
      subst hk
      simpa [Chain.acctOrEmpty, ha] using inited_lamports.2.2)
    rw [paid_at ha]
    unfold pay
    split
    · rename_i hk
      subst hk
      have h1 : a.lamports = 1 := by simpa [Chain.acctOrEmpty, ha] using inited_lamports.1
      exact ⟨a.lamports + 1000, by rw [h1]; decide, rfl⟩
    · exact ⟨a.lamports, Nat.le_refl _, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hPost
    have hSame : b.owner = target := by
      unfold pay at hOwn
      split at hOwn
      · exact hOwn
      · split at hOwn <;> exact hOwn
    rcases hOld with hNone | ⟨a, ha, hNe⟩
    · rw [hb] at hNone
      cases hNone
    · rw [hb] at ha
      cases ha
      exact absurd hSame hNe

private theorem paid_outside : outsideStep mPid initedChain paidChain :=
  ⟨systemProgId, by decide, paid_instruction⟩

/-- **Worked PropAMM trace with another program's instruction.** `c1` is a genesis state of the
    contract; a System instruction moves 1000 lamports from a wallet to the context account (`c2`,
    lamports conserved between the two); a quote by the program then succeeds (`c3`), and the
    context is still owned by the program with the same owner and allowlist. -/
theorem prop_outside_quote_trace :
    ∃ (pid key wallet : Pubkey) (v : PropPin) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (c1 c2 c3 : Chain),
      let K := propContract pid key v
      K.Genesis c1 ∧ AgaveExternalIxStep systemProgId (fun _ => False) (fun _ => False)
        (fun _ => True) c1 c2 ∧
      (c1.acctOrEmpty key).lamports = 1 ∧ (c2.acctOrEmpty key).lamports = 1001 ∧
      (c1.acctOrEmpty wallet).lamports = 5000 ∧ (c2.acctOrEmpty wallet).lamports = 4000 ∧
      byteArrayRead ix 0 = 2 ∧
      K.Step (fun _ => False) (fun _ => False) (fun _ => True) c1 .externalBenign c2 ∧
      K.Step (fun _ => False) (fun _ => False) (fun _ => True) c2 (.tx ms sg ix) c3 ∧
      ReachChain (K.Step (fun _ => False) (fun _ => False) (fun _ => True)) c1 c3
        [.externalBenign, .tx ms sg ix] ∧
      PropBound pid key v c3 := by
  have hB : AgaveTxBounds startChain mInitMetas [mCtxKey, mOwnerKey] initIx := by
    refine ⟨by decide, ?_, by decide +kernel⟩
    intro m hm
    simp only [mInitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide +kernel
  have hL : Live startChain mInitMetas := by
    refine live_of_lamports_pos fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  have hOk : matcherOk startChain mPid mInitMetas [mCtxKey, mOwnerKey] initIx = true := by
    decide +kernel
  obtain ⟨ctx, owner, rest, ctx', hMs, hRest⟩ :=
    matcherInitPinsAuthorityAndFrame_proved startChain mPid mInitMetas [mCtxKey, mOwnerKey] initIx
      hB hL (by decide) (by decide) hOk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCtx, _, hMagic, _⟩ := hRest
  cases (List.cons.inj hMs).1
  have hInit : initedChain.accts mCtxKey = some ctx' := hCtx
  have hA : initedChain.acctOrEmpty mCtxKey = ctx' := by simp [Chain.acctOrEmpty, hInit]
  have hGen : (propContract mPid mCtxKey (propPinOf ctx'.data)).Genesis initedChain :=
    ⟨startChain, ⟨mCtxKey, true⟩, [⟨mOwnerKey, false⟩], [mCtxKey, mOwnerKey], initIx, hB, hL,
      by decide, by decide, hOk, rfl, rfl, fun a ha => by
        cases Option.some.inj (ha.symm.trans hInit)
        exact ⟨hMagic, rfl, rfl, fun _ _ => rfl⟩⟩
  have hLam1 := inited_lamports.1
  have hTop : paidChain.accts mCtxKey = some { ctx' with lamports := ctx'.lamports + 1000 } := by
    rw [paid_at hInit]
    rfl
  have hLam2 : (paidChain.acctOrEmpty mCtxKey).lamports = 1001 := by
    simp only [Chain.acctOrEmpty, hTop]
    rw [← hA, hLam1]
    rfl
  have hWallet : (paidChain.acctOrEmpty payerKey).lamports = 4000 := by decide +kernel
  have hB2 : AgaveTxBounds paidChain mQuoteMetas [] quoteIx := by
    refine ⟨by decide, ?_, by decide +kernel⟩
    intro m hm
    simp only [mQuoteMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    decide +kernel
  have hL2 : Live paidChain mQuoteMetas := by
    intro k hk a ha
    have hk' : k = mCtxKey := by
      by_cases h : k = mCtxKey
      · exact h
      · simp [mQuoteMetas, metaIsWritable, Ne.symm h] at hk
    subst hk'
    have h : a.lamports = 1001 := by simpa [Chain.acctOrEmpty, ha] using hLam2
    rw [h]
    decide
  have hOk2 : matcherOk paidChain mPid mQuoteMetas [] quoteIx = true := by decide +kernel
  have hStep1 : (propContract mPid mCtxKey (propPinOf ctx'.data)).Step
      (fun _ => False) (fun _ => False) (fun _ => True) initedChain .externalBenign paidChain :=
    (propContract mPid mCtxKey (propPinOf ctx'.data)).step_outside paid_outside paid_outside
  have hStep2 : (propContract mPid mCtxKey (propPinOf ctx'.data)).Step
      (fun _ => False) (fun _ => False) (fun _ => True) paidChain (.tx mQuoteMetas [] quoteIx)
      ((plainProgram Percolator.Matcher.dispatch).run paidChain mPid mQuoteMetas [] quoteIx) :=
    .tx _ _ _ _ ⟨hB2, hL2⟩ (fun k hk => by cases hk) (by rw [plainProgram_ok]; exact hOk2)
  have hReach : ReachChain ((propContract mPid mCtxKey (propPinOf ctx'.data)).Step
      (fun _ => False) (fun _ => False) (fun _ => True)) initedChain
      ((plainProgram Percolator.Matcher.dispatch).run paidChain mPid mQuoteMetas [] quoteIx)
      [.externalBenign, .tx mQuoteMetas [] quoteIx] := .cons hStep1 (.single hStep2)
  exact ⟨mPid, mCtxKey, payerKey, propPinOf ctx'.data, mQuoteMetas, [], quoteIx, initedChain,
    paidChain, _, hGen, paid_instruction, hLam1, hLam2, inited_lamports.2.1, hWallet, by decide,
    hStep1, hStep2, hReach, (propContract mPid mCtxKey (propPinOf ctx'.data)).trace hGen hReach⟩

end Percolator.Audit

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."
