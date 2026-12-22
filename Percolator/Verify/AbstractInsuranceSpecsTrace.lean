import Percolator.Verify.PromiseInsuranceTxSpecs
/-!
# Insurance pool traces over serialized transactions (issue #201)
`CombinedInsStep` interleaves the module's `Deposit` / `Withdraw` (`ModuleInsStep`), each run on a
`serializeTxWithCpi` state under `AgaveTxBounds`, with Core market steps obeying `MktInsStepLaw`. Serialization
fixes the stack, the empty callee link list and the CPI handler. `Deposit` derives market caller-writability
unconditionally, and `Withdraw` derives it whenever the payout is positive (a zero-payout withdrawal may succeed
with a read-only market), so no step assumes any of them.
-/
open LeanSVM
open LeanSVM.Verify
open Percolator.InsuranceModule Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.PromiseInsuranceTxSpecs
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsuranceSpecs
private abbrev poolState (s : SvmState) (market pool : AccountView) :=
  ((s.readU64 (market.dataPtr + MktOff.insurance)).toNat, (s.readU64 (market.dataPtr + MktOff.insFronted)).toNat,
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat, decide (s.readU8 (market.dataPtr + MktOff.status) =
    STATUS_RESOLVED))
/-- One InsuranceModule `Deposit` or `Withdraw`, run on a serialized transaction. -/
inductive ModuleInsStep (percProgId poolKey : Pubkey) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {txIx : ByteArray} {txPid : Pubkey}
      {cpi : VerifyCpiHandler} {s s' : SvmState} {a : InsLiquidityAccounts}
      (tx : s = serializeTxWithCpi c metas signers txIx txPid cpi) (bounds : AgaveTxBounds c metas signers txIx)
      (kind : peekPoolKind ACC_MEM_LO s = .ok 0 s) (run : handleDeposit ACC_MEM_LO s = .ok () s')
      (parse : a.Parsed ACC_MEM_LO s) (pool : accKey s a.pool = poolKey) (core : accKey s a.core = percProgId)
      (init : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : LiquidityLayout s a.pool a.receipt a.dex a.market a.core
        [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram]
        [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram])
      (contract : CoreInsDepositCpiContract percProgId cpi) :
      ModuleInsStep percProgId poolKey (poolState s a.market a.pool) (poolState s' a.market a.pool)
  | modWithdraw {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {txIx : ByteArray} {txPid : Pubkey}
      {cpi : VerifyCpiHandler} {s s' : SvmState} {a : InsLiquidityAccounts}
      (tx : s = serializeTxWithCpi c metas signers txIx txPid cpi) (bounds : AgaveTxBounds c metas signers txIx)
      (kind : peekPoolKind ACC_MEM_LO s = .ok 0 s) (run : handleWithdraw ACC_MEM_LO s = .ok () s')
      (parse : a.Parsed ACC_MEM_LO s) (pool : accKey s a.pool = poolKey) (core : accKey s a.core = percProgId)
      (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId))
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (contract : CoreInsWithdrawCpiContract percProgId cpi) :
      ModuleInsStep percProgId poolKey (poolState s a.market a.pool) (poolState s' a.market a.pool)
/-- A module step, or a Core market step that obeys `MktInsStepLaw`. -/
inductive CombinedInsStep (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | module {st1 st2 : Nat × Nat × Nat × Bool} (h : ModuleInsStep percProgId poolKey st1 st2) :
      CombinedInsStep percProgId poolKey maxFrontBps st1 st2
  | coreMktStep {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat} (hLaw : MktInsStepLaw percProgId signers m1 m2)
      (hL1 : isLiveMktAcct percProgId m1) (hL2 : isLiveMktAcct percProgId m2)
      (hAuthEq : acctMktInsuranceAuth m1 = poolKey) (hPoolNZ : poolKey ≠ Pubkey.zero) (hNoSig : poolKey ∉ signers)
      (hMaxBps : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED))
abbrev CombinedInsTrace (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop := Star (CombinedInsStep percProgId poolKey maxFrontBps)
theorem moduleInsStep_refines_insPoolTrace {percProgId poolKey : Pubkey} {st1 st2 : Nat × Nat × Nat × Bool}
    (hStep : ModuleInsStep percProgId poolKey st1 st2) (maxFrontBps : Nat) : InsPoolTrace maxFrontBps st1 st2 := by
  cases hStep with
  | @modDeposit _ _ _ _ _ _ _ _ a tx bounds kind run parse _ core init layout contract =>
    subst tx
    obtain ⟨_, parse', writable, -⟩ := tx_insDeposit_refines_gen bounds kind run
    cases parse.unique parse'
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, pc, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, ref⟩ := compiled_insDeposit_refines_insPoolStep
        (by decide : 672 < STACK_MEM_HI.toNat) (Nat.le_refl _) kind run
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, pc, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hM⟩ := ref ⟨layout, writable⟩ rfl contract
    exact .single ((hM.resolve_left fun h => absurd h.1 (Nat.ne_of_gt init)).2.2.2.2.2.2.1 maxFrontBps)
  | @modWithdraw _ _ _ _ _ _ _ _ a tx bounds kind run parse _ core own len magic mktId burn
      layout contract =>
    subst tx
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, pc, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, _, _, ref⟩ := tx_insWithdraw_refines_insPoolStep bounds kind run
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, pc, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, facts⟩ := ref own len magic mktId layout contract
    exact .single ((facts.2.2.2.2.2.2.2.2.2.2.2.2.2 burn).1 maxFrontBps)
theorem combinedInsStep_refines_insPoolTrace {percProgId poolKey : Pubkey} {maxFrontBps : Nat}
    {st1 st2 : Nat × Nat × Nat × Bool} (hStep : CombinedInsStep percProgId poolKey maxFrontBps st1 st2)
    (hPreResF : st1.2.2.2 = true → st1.2.1 = 0) : InsPoolTrace maxFrontBps st1 st2 := by
  cases hStep with
  | module h => exact moduleInsStep_refines_insPoolTrace h maxFrontBps
  | coreMktStep hLaw hL1 hL2 hAuthEq hPoolNZ hNoSig hMaxBps =>
    subst hAuthEq hMaxBps
    exact core_mktInsStepLaw_refines_insPoolTrace hLaw hL1 hL2 hPoolNZ hNoSig
      (fun hSt1 => hPreResF (decide_eq_true hSt1))
theorem combinedInsTrace_refines_insPoolTrace
    {percProgId poolKey : Pubkey} {maxFrontBps : Nat} {st0 stN : Nat × Nat × Nat × Bool}
    (hTr : CombinedInsTrace percProgId poolKey maxFrontBps st0 stN)
    (hPreResF : st0.2.2.2 = true → st0.2.1 = 0) : InsPoolTrace maxFrontBps st0 stN := by
  induction hTr with
  | refl => exact Star.refl _
  | @snoc _ _ _ hSt ih =>
    exact InsPoolTrace.trans ih
      (combinedInsStep_refines_insPoolTrace hSt (fun hR => insPoolTrace_res_implies_f_zero ih hPreResF hR))
end Percolator.Verify.AbstractInsuranceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsuranceSpecs."
