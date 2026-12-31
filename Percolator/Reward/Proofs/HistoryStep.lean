import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.TransactionStepWhere
import Percolator.Reward.Proofs.InitRewardPromises
import Percolator.Reward.Proofs.StartEpochRun
import Percolator.Reward.Proofs.CollectRun
import Percolator.Reward.Proofs.SubmitBidRun
import Percolator.Reward.Proofs.SettleEpochRun
import Percolator.Reward.Proofs.ClaimQuoteRun

/-!
# Percolator.Reward.Proofs.HistoryStep

An instruction of the program in a history is one successful call of one of the six ops.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Input LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open Percolator Percolator.Reward.Handlers
open Percolator.Reward.Audit

local notation "entry" => Percolator.Reward.Handlers.dispatch

/-- A successful instruction has the opcode byte of one of the six ops. -/
theorem opcode_of_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (hB : AgaveTxBounds c ms sg ix) {st post : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (run : entry ACC_MEM_LO st = .ok () post) :
    0 < ix.size ∧ (byteArrayRead ix 0 = 0 ∨ byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2 ∨
      byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5) := by
  let b := CommitCoverage.fullBundle (progId := pid) hB
  have hv : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (hB.valid_input pid)
  have hLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  unfold Handlers.dispatch at run
  rw [CheckedDispatch.bind_ok hv.parseIxOnly_valid] at run
  dsimp only at run
  by_cases hPos : 0 < ix.size
  · refine ⟨hPos, ?_⟩
    have hGe : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
      rw [hLen]
      exact hPos)
    have hTag : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
      have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
        TxBuilderAuto.readIxByte b 0 hPos
      exact (congrFun same _).trans h
    simp only [SolanaM.require, decide_eq_true hGe, ↓reduceIte, Bind.bind, SolanaM.bind,
      SolanaM.pure, loadU8, rawLoadU8] at run
    rw [hTag] at run
    by_cases h0 : byteArrayRead ix 0 = 0
    · exact .inl h0
    by_cases h1 : byteArrayRead ix 0 = 1
    · exact .inr (.inl h1)
    by_cases h2 : byteArrayRead ix 0 = 2
    · exact .inr (.inr (.inl h2))
    by_cases h3 : byteArrayRead ix 0 = 3
    · exact .inr (.inr (.inr (.inl h3)))
    by_cases h4 : byteArrayRead ix 0 = 4
    · exact .inr (.inr (.inr (.inr (.inl h4))))
    by_cases h5 : byteArrayRead ix 0 = 5
    · exact .inr (.inr (.inr (.inr (.inr h5))))
    simp [h0, h1, h2, h3, h4, h5, SolanaM.fail] at run
  · have hGe : ¬ UInt64.ofNat ix.size ≥ 1 := fun h => by
      have := UInt64.le_iff_toNat_le.mp h
      rw [hLen] at this
      exact hPos this
    simp [SolanaM.require, hGe, Bind.bind, SolanaM.bind, SolanaM.fail] at run

/-- To show `P` for an instruction that the program runs, show it for each op. With each comes what is known of who
signed and of the programs that are called. -/
theorem ours_cases {P : Chain → Chain → Prop} {dep : Deployment} {good : VerifyCpiHandler → List (List UInt8) → Prop}
    {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}
    (program : dep.entrypoint = entry) (step : EntryStepWhere dep good c (.ours ms sg ix calls) c')
    (signed : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns sg →
      (∀ d : InitReward.Call, d.metas = ms → d.pid = dep.progId → d.ok → P d.c d.committed) ∧
      (∀ d : StartEpoch.Call, d.metas = ms → d.pid = dep.progId → d.ok → P d.c d.committed) ∧
      (∀ d : SubmitBid.Call, d.metas = ms → d.pid = dep.progId → d.sg = sg → d.ok → P d.c d.committed) ∧
      (∀ d : SettleEpoch.Call, d.metas = ms → d.pid = dep.progId → d.ok → P d.c d.committed) ∧
      (∀ d : ClaimQuote.Call, d.metas = ms → d.pid = dep.progId → d.sg = sg → d.ok → P d.c d.committed) ∧
      (∀ d : Collect.Call, d.metas = ms → d.pid = dep.progId → d.c = c → good d.cpi d.linked → d.ok →
        P d.c d.committed)) : P c c'  := by
  obtain ⟨cpi, linked, returns, post, holds_, policy, signers, bounds, unlinked, run, recorded, rfl⟩ := step
  obtain ⟨init, start, bid, settle, claim, collect⟩ := signed signers
  rw [program] at run
  have go : ∀ (op : UInt8) (n : Nat) (one : Ptr → SolanaM Unit) (bad : UInt64), byteArrayRead ix 0 = op →
      0 < ix.size → n < 2 ^ 64 →
      (∀ st : SvmState, st.mem = (serializeTx c ms sg ix dep.progId).mem →
        entry ACC_MEM_LO st = CheckedDispatch.exactly n one bad ACC_MEM_LO st) →
      (∀ d : Attempt entry op n, d.metas = ms → d.pid = dep.progId → d.sg = sg → d.cpi = cpi → d.linked = linked →
        d.c = c →
        d.ok → P d.c d.committed) →
      P c (commitIx c ms sg post) := by
    intro op n one bad byte long small routes holds
    have ran : RanCalling (CheckedDispatch.exactly n one bad) c ms sg ix dep.progId (commitIx c ms sg post)
        calls :=
      ⟨{ serializeTxWithCpi c ms sg ix dep.progId cpi with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns }, post,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked,
        (routes { serializeTxWithCpi c ms sg ix dep.progId cpi with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns } rfl).symm.trans run, rfl, recorded⟩
    obtain ⟨count, -⟩ := RanCalling.exactly bounds ran small
    let d : Attempt entry op n :=
      { c := c, pid := dep.progId, sg := sg, ix := ix, metas := ms, cpi := cpi, linked := linked,
        returns := returns, enough := Nat.le_of_eq count.symm, fits := bounds, opcode := ⟨long, byte⟩,
        policy := policy, unlinked := unlinked }
    have ok : d.ok := ⟨post, run⟩
    have after : d.committed = commitIx c ms sg post := by
      show (match entry ACC_MEM_LO d.start with
        | .ok _ post => commitIx d.c d.metas d.sg post
        | .err _ _ => d.c) = _
      rw [show entry ACC_MEM_LO d.start = .ok () post from run]
    have := holds d rfl rfl rfl rfl rfl rfl ok
    rwa [after] at this
  obtain ⟨long, byte⟩ := opcode_of_ok bounds (st := { serializeTxWithCpi c ms sg ix dep.progId cpi with
    linkedCalleeProgs := linked, cpiReturnDataHandler := returns }) rfl run
  rcases byte with h | h | h | h | h | h
  · exact go 0 10 _ _ h long (by decide)
      (fun st same => InitReward.routed _ _ _ _ _ st bounds same long h)
      fun d m p _ _ _ _ ok => init d m p ok
  · exact go 1 _ _ _ h long (by decide)
      (fun st same => StartEpoch.routed _ _ _ _ _ st bounds same long h)
      fun d m p _ _ _ _ ok => start d m p ok
  · exact go 2 _ _ _ h long (by decide)
      (fun st same => (SubmitBid.dispatch_eq bounds same long h).trans (by rw [SubmitBid.handle_eq]))
      fun d m p s _ _ _ ok => bid d m p s ok
  · exact go 3 _ _ _ h long (by decide)
      (fun st same => SettleEpoch.dispatch_eq bounds same long h)
      fun d m p _ _ _ _ ok => settle d m p ok
  · exact go 4 _ _ _ h long (by decide)
      (fun st same => ClaimQuote.dispatch_eq bounds same long h)
      fun d m p s _ _ _ ok => claim d m p s ok
  · exact go 5 _ _ _ h long (by decide)
      (fun st same => Collect.dispatch_eq bounds same long h)
      fun d m p _ cp lk cc ok => collect d m p cc (cp ▸ lk ▸ holds_) ok

end Percolator.Reward.Proofs.History
