import LeanSVM.Verify.SignedMint
import LeanSVM.Verify.TypedTrail
import Percolator.Verify.TypedCertifiedIncentivesModule
import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.ExitViewAuto
import Percolator.Verify.AbstractIncentivesSpecs

/-! Forward issuance for a parsed incentive claim. -/
set_option autoImplicit false
namespace Percolator.Verify.PromiseIncentiveClaim
open LeanSVM LeanSVM.Math LeanSVM.Verify MathSpecs TxForward ExitViewAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM.CPI
open Percolator.IncentivesModule Percolator.Verify.AbstractIncentivesSpecs
open Percolator.GovernanceModule (checkRec)

/-- A single deadline bound pays for all four checked operations. -/
theorem open_now (g l e : UInt64) (s : SvmState)
    (due : claimOpenSlotNat g.toNat l.toNat e.toNat ≤ s.slot.toNat) :
    ∃ start stop first, claimOpenSlot g l e s = .ok (start, stop, first) s ∧ first ≤ s.slot := by
  unfold claimOpenSlotNat at due
  have bound := s.slot.toNat_lt
  have mul : e.toNat * l.toNat < 2 ^ 64 := by omega
  have m := MathAuto.toNat_mul_eq mul
  have a1 : g.toNat + (e * l).toNat < 2 ^ 64 := by omega
  have w := MathAuto.toNat_add_eq a1
  have a2 : (g + e * l).toNat + l.toNat < 2 ^ 64 := by omega
  have z := MathAuto.toNat_add_eq a2
  have a3 : (g + e * l + l).toNat + (submitGraceSlots l).toNat < 2 ^ 64 := by
    rw [submitGraceSlots_toNat]
    omega
  refine ⟨g + e * l, g + e * l + l, g + e * l + l + submitGraceSlots l, ?_, ?_⟩
  case refine_2 => rwa [UInt64.le_iff_toNat_le, Kit.claimOpenSlot_toNat mul a1 a2 a3]
  unfold claimOpenSlot
  rw [bind_ok (checkedMul64_succeeds _ _ _ mul), bind_ok (checkedAdd64_succeeds _ _ _ a1),
    bind_ok (checkedAdd64_succeeds _ _ _ a2), bind_ok (checkedAdd64_succeeds _ _ _ a3)]
  rfl

variable {s : SvmState} {i : Ptr} {specs : List SerializedAccSpec} {width : UInt64}

local notation "a" => accPtr i specs
local notation "cfg" => IncentiveConfig.read s (dataPtr (a 0))
local notation "pool" => EpochPool.read s (dataPtr (a 1))
local notation "chk" => ReceiptCheckpoint.read s (dataPtr (a 2))
local notation "prog" => afterAccsPtr i specs + 8 + width
def payout (e : EpochPool) (k : ReceiptCheckpoint) : Nat :=
  floorMulDiv k.epochScore.toNat e.epochMintCap.toNat e.totalScore.toNat
local notation "quote" => payout pool chk

structure Record (st : SvmState) (acc : AccountView) (pid size : Ptr) (magic : UInt32) : Prop where
  owner : readPubkey st (ownerPtr acc) = readPubkey st pid
  len : st.readU64 (acc + ABI.accDataLenOffset) = size
  tag : st.readU32 (dataPtr acc + 0) = magic

variable (s i specs width) in
structure Ready : Prop where
  valid : ValidSerializedInput s i specs width
  len : 8 ≤ specs.length
  nd : ∀ j (hj : j < 8), (specs[j]'(Nat.lt_of_lt_of_le hj len)).isDup = false
  config : Record s (a 0) prog IncentiveConfig.size INC_CFG_MAGIC
  epoch : Record s (a 1) prog EpochPool.size INC_POOL_MAGIC
  receipt : Record s (a 2) prog ReceiptCheckpoint.size INC_CHK_MAGIC
  signed : (s.readU8 (a 3 + ABI.accIsSignerOffset) != 0) = true
  wr : ∀ j ∈ [1, 2], (s.readU8 (a j + ABI.accIsWritableOffset) != 0) = true
  token : accKey s (a 7) = splTokenProgId
  poolCfg : (pool).cfg = accKey s (a 0)
  target : (pool).target = (chk).target
  chkCfg : (chk).cfg = accKey s (a 0)
  owner : (chk).owner = accKey s (a 3)
  mint : (cfg).mint = accKey s (a 4)
  room : StackRoom s 417
  align : s.stackSp.toNat % 8 = 0
  due : claimOpenSlotNat (cfg).genesisSlot.toNat (cfg).epochLenSlots.toNat (pool).epoch.toNat ≤ s.slot.toNat
  fresh : (chk).lastEpoch = (pool).epoch ∧ (chk).hasClaimed = 0
  score : 0 < (chk).epochScore ∧ (chk).epochScore ≤ (pool).totalScore
  capped : 0 < (pool).epochMintCap ∧ (pool).epochMintCap ≤ (cfg).terminalEpochMint
  budget : (pool).totalMinted.toNat + quote ≤ (pool).epochMintCap.toNat

private theorem Record.run {j : Nat} {size : Ptr} {magic : UInt32} (h : Ready s i specs width)
    (hj : j < 8) (r : Record s (a j) prog size magic) : checkRec (a j) prog size magic s = .ok () s := by
  unfold checkRec
  rw [bind_ok (h.valid.requireNonDup_at (Nat.lt_of_lt_of_le hj h.len) (h.nd _ hj) _),
    bind_ok (fwd_pubkeyEq_true _ _ _ r.owner).run, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (fwd_dataLen _ _).run, bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr r.len)),
    bind_ok (fwd_loadU32 _ _ _).run]
  exact require_succeeds _ _ _ (beq_iff_eq.mpr r.tag)

/-- Construct the pre-mint state and the exact CPI arguments without assuming a successful run. -/
theorem claim_prefix (h : Ready s i specs width) :
    ∃ mid, StackRoom mid 369 ∧
      claimPrefix i s = .ok (a 7, a 4, a 5, a 6, UInt64.ofNat quote, keyPtr (a 0), (cfg).pdaBump) mid ∧
      (SpanValid (dataPtr (a 1)) EpochPool.size → SpanValid (dataPtr (a 2)) ReceiptCheckpoint.size →
        spansDisjoint (dataPtr (a 2)) ReceiptCheckpoint.size (dataPtr (a 1)) EpochPool.size →
        (ReceiptCheckpoint.read mid (dataPtr (a 2))).hasClaimed = 1 ∧
        (EpochPool.read mid (dataPtr (a 1))).totalMinted.toNat = (pool).totalMinted.toNat + quote) := by
  obtain ⟨_, t, clock, rfl, sp⟩ := fwd_getClockSlot s (h.room.mono (by decide)) h.align
  obtain ⟨_, _, _, deadline, due⟩ := open_now _ _ _ t (clock.slotEq.symm ▸ h.due)
  have room : StackRoom t 377 := by
    have lo := h.room.1
    have hi := h.room.2
    rw [StackRoom, sp, u64_sub_toNat_noWrap (Nat.le_trans (by decide) lo),
      show (40 : UInt64).toNat = 40 from rfl]
    exact ⟨by omega, by omega⟩
  have limit := h.budget
  have fit := (pool).epochMintCap.toNat_lt
  have small : quote < 2 ^ 64 := by omega
  have exactQuote : (UInt64.ofNat quote).toNat = quote := Nat.mod_eq_of_lt small
  have total := UInt64.lt_of_lt_of_le h.score.1 h.score.2
  have md := fwd_md (chk).epochScore (pool).epochMintCap (pool).totalScore t
    (fun e => (UInt64.not_lt.mpr (UInt64.le_refl 0)) (e ▸ total)) small (room.mono (by decide))
  let u := SvmStep.state
    (mulDiv64 (chk).epochScore (pool).epochMintCap (pool).totalScore t)
  have sum : (pool).totalMinted.toNat + (UInt64.ofNat quote).toNat < 2 ^ 64 := by omega
  have minted := MathAuto.toNat_add_eq sum
  have ok : (pool).totalMinted + UInt64.ofNat quote ≤ (pool).epochMintCap :=
    UInt64.le_iff_toNat_le.mpr (by rwa [minted, exactQuote])
  let next := u.writeU8 (dataPtr (a 2) + ReceiptCheckpoint.hasClaimedOff) 1
  let mid := next.writeU64 (dataPtr (a 1) + EpochPool.totalMintedOff) ((pool).totalMinted + UInt64.ofNat quote)
  refine ⟨mid, md.2.2.1 369 room, ?_, ?_⟩
  case refine_2 =>
    intro p k dis
    have v : (EpochPool.read mid (dataPtr (a 1))).totalMinted = (pool).totalMinted + UInt64.ofNat quote := by
      unfold mid
      svm_struct_update
    rw [v, minted, exactQuote]
    refine ⟨?_, rfl⟩
    unfold mid next
    svm_struct_update
  have len := h.len
  have count : decide (UInt64.ofNat specs.length ≥ 8) = true := by
    apply decide_eq_true
    apply UInt64.le_iff_toNat_le.mpr
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.valid.lenLt64]
  have nc (j : Nat) (hj : j < 7) := h.valid.nextCursor_at (k := j) (by omega)
  have nd (j : Nat) (hj : j < 8) := h.valid.requireNonDup_at (Nat.lt_of_lt_of_le hj len) (h.nd j hj) IErr.badParams
  unfold claimPrefix
  refine (bind_ok h.valid.parseIxOnly_valid).trans ?_
  refine (bind_ok (require_succeeds _ _ _ count)).trans ?_
  iterate 7 refine (bind_ok (nc _ (by decide))).trans ?_
  rw [bind_ok (h.config.run h (by decide)), bind_ok (h.epoch.run h (by decide)),
    bind_ok (h.receipt.run h (by decide))]
  iterate 5 refine (bind_ok (nd _ (by decide))).trans ?_
  refine (bind_ok (fwd_isSigner _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ h.signed)).trans ?_
  iterate 2
    refine (bind_ok (fwd_isWritable _ _).run).trans ?_
    refine (bind_ok (require_succeeds _ _ _ (h.wr _ (by decide)))).trans ?_
  refine (bind_ok (fwd_checkTokenProg _ _ h.token).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ h.poolCfg).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ h.target).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ h.chkCfg).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ h.owner).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ h.mint).run).trans ?_
  iterate 5 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  iterate 4 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  refine (bind_ok clock.run).trans ?_
  refine (bind_ok deadline).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true (clock.slotEq ▸ due)))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ ?_)).trans ?_
  · simp only [Bool.and_eq_true, beq_iff_eq]
    exact h.fresh
  refine (bind_ok (require_succeeds _ _ _ ?_)).trans ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h.score.1, total⟩, h.capped.1⟩
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.capped.2))).trans ?_
  refine (bind_ok md.1.run).trans ?_
  refine (bind_ok (checkedAdd64_succeeds _ _ _ sum)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true ok))).trans ?_
  rfl

open SignedMint CpiInvokeAuto

variable (s i specs) in
def mintRequest : Request :=
  ⟨a 7, a 4, a 5, a 6, UInt64.ofNat quote, TAG_INC_MINT, keyPtr (a 0), (cfg).pdaBump⟩

/-- Opcode 3 constructs the exact mint request. SPL and runtime guards on that request imply
    dispatch success and equal increases in mint supply and destination balance. -/
theorem claim_epoch (h : Ready s i specs width) (len : 1 ≤ width.toNat)
    (tag : s.readU8 (afterAccsPtr i specs + 8) = 3) :
    let q := mintRequest s i specs
    ∃ mid u, let b := mid.stackSp - 96
      let L := layout q b
      claimPrefix i s = .ok (a 7, a 4, a 5, a 6, q.amount, keyPtr (a 0), q.bump) mid ∧
      CpiInvokeSpec (prepared q mid b) u L.call (a 7) ⟨b - 272 + 256, 9⟩ L.entries L.views ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [7] ++ u64ToLeBytes q.amount ∧
      q.amount.toNat = quote ∧
      ∀ m d auth, MintReady u L.call m d auth q.amount →
        ∃ t, Percolator.IncentivesModule.dispatch i s = .ok () t ∧ SignedCpiCallSpec L.call u t ∧
          (t.readU64 (m.dataPtr + 36)).toNat = (u.readU64 (m.dataPtr + 36)).toNat + quote ∧
          (t.readU64 (d.dataPtr + 64)).toNat = (u.readU64 (d.dataPtr + 64)).toNat + quote := by
  intro q
  obtain ⟨mid, room, pre, _⟩ := claim_prefix h
  have mem : ∀ v ∈ views q, WireAuto.CpiBufAuto.inAccMem v 88 := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (show v ∈ [4, 5, 6].map (accPtr i specs) from hv)
    have lt : j < 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    have span := h.valid.header_spanValid (Nat.lt_of_lt_of_le lt h.len)
    rw [accHeaderSize, h.nd j lt] at span
    exact span
  obtain ⟨u, wire, bytes, stageEq⟩ := stage q mid room mem
  have amount : q.amount.toNat = quote :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left ..) h.budget) (pool).epochMintCap.toNat_lt)
  refine ⟨mid, u, pre, wire, bytes, amount, fun _ _ _ ok => ?_⟩
  obtain ⟨t, run, spec, supply, dest⟩ := ok.paid wire.dataLen bytes
  have opcode : CheckedDispatch.OpcodeInput 3 i s := ⟨_, _, _, _, h.valid.parseIxOnly_valid, len, tag⟩
  rw [amount] at supply dest
  refine ⟨t, ?_, spec, supply, dest⟩
  exact (TypedCertifiedIncentivesModule.dispatch_eq_of_opcode opcode).trans
    (show handleClaimEpoch i s = .ok () t from (bind_ok pre).trans (stageEq.trans run))

end Percolator.Verify.PromiseIncentiveClaim
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseIncentiveClaim."
