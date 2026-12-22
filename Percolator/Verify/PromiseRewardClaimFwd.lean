import LeanSVM.Verify.ExitViewAuto
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Token2022Specs
import Percolator.Verify.TypedCertifiedRewardModule

/-!
Reward auction opcode 4 (#200, #206). A positive claim refunds the receipt rent and books the exact
floor payout before the signed transfer. A final claim also rolls the remaining rounding dust forward.
The transfer theorem uses the classic SPL input and PDA contracts at the constructed transfer state.
-/
set_option autoImplicit false
namespace Percolator.Verify.PromiseRewardClaimFwd

open LeanSVM LeanSVM.Verify MathSpecs TxForward
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.ExitViewAuto (checked sameKey distinct)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator.RewardModule

variable {s : SvmState} {c e r b : Ptr}

local notation "cl" => r + ABI.accLamportsOffset
local notation "bl" => b + ABI.accLamportsOffset
local notation "rd" => dataPtr r

structure Layout (cfg epoch rec bidder : Ptr) : Prop where
  lo : ACC_MEM_LO.toNat ≤ cfg.toNat
  epochAfter : cfg.toNat + 408 ≤ epoch.toNat
  receiptAfter : epoch.toNat + 112 ≤ rec.toNat
  bidderAfter : rec.toNat + 208 ≤ bidder.toNat
  hi : bidder.toNat + 88 < 2 ^ 64

local notation "pot" => s.readU64 (e + EpochOff.quotePot)
local notation "total" => s.readU64 (e + EpochOff.totalBids)
local notation "virt" => s.readU64 (e + EpochOff.virtBids)
local notation "bid" => s.readU64 (rd + BidOff.amount)
local notation "paid" => s.readU64 (e + EpochOff.quotePaid)
local notation "prior" => s.readU64 (e + EpochOff.claimedQuote)
local notation "taken" => s.readU64 (e + EpochOff.claimedBids)
local notation "pending" => s.readU64 (c + RewOff.pendingClaims)
local notation "reserve" => s.readU64 (c + RewOff.rolloverQuote)
local notation "nextBids" => taken + bid

variable (s e r) in
def payout : UInt64 := UInt64.ofNat (batchPayoutNat (pot).toNat (bid).toNat (total).toNat (virt).toNat)

local notation "amount" => payout s e r
local notation "nextPaid" => prior + amount

variable (s e r) in
def finalDust : UInt64 :=
  if nextBids == total then paid - nextPaid else 0

local notation "dust" => finalDust s e r

variable (s c e r b) in
/-- Remaining bid and quote budgets, the amount due, and headroom for rent and dust. -/
structure Budget : Prop where
  positive : bid > 0
  denom : (total).toNat + (virt).toNat < 2 ^ 64
  bidCap : (taken).toNat + (bid).toNat ≤ (total).toNat
  pay : amount > 0
  quoteCap : (prior).toNat + (amount).toNat ≤ (paid).toNat
  pendingCap : (amount).toNat + (dust).toNat ≤ (pending).toNat
  rollover : (reserve).toNat + (dust).toNat < 2 ^ 64
  refund : (s.readU64 bl).toNat + (s.readU64 cl).toNat < 2 ^ 64

variable (s c e r b) in
/-- Ledger and receipt values after booking the payout and sweeping `extra` units of dust. -/
structure Posted (t : SvmState) (extra : UInt64) : Prop where
  dead : t.readU32 (rd + BidOff.magic) = MAGIC_CLOSED
  closed : t.readU64 cl = 0
  refund : t.readU64 bl = s.readU64 bl + s.readU64 cl
  bids : t.readU64 (e + EpochOff.claimedBids) = nextBids
  quote : t.readU64 (e + EpochOff.claimedQuote) = nextPaid + extra
  remaining : t.readU64 (c + RewOff.pendingClaims) = pending - amount - extra
  rollover : t.readU64 (c + RewOff.rolloverQuote) = reserve + extra
  paidEq : t.readU64 (e + EpochOff.quotePaid) = paid
  decimals : t.readU8 (c + RewOff.quoteDecimals) = s.readU8 (c + RewOff.quoteDecimals)
  bump : t.readU8 (c + RewOff.pdaBump) = s.readU8 (c + RewOff.pdaBump)

private theorem add_budget {x y z : UInt64} (h : x.toNat + y.toNat ≤ z.toNat) :
    x.toNat + y.toNat < 2 ^ 64 ∧ x + y ≤ z :=
  let fit := Nat.lt_of_le_of_lt h z.toNat_lt
  ⟨fit, UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq (u64_add_toNat_noWrap fit)) h)⟩

private theorem word (t : SvmState) (ptr off val : UInt64) :
    ∃ v, v = t.writeU64 (ptr + off) val ∧ storeU64 ptr off val t = .ok () v :=
  ⟨_, rfl, rfl⟩

abbrev BeforeTokens (bidder : Ptr) (st t : SvmState) : Prop :=
  MemStackOr st t (fun y => y.toNat < bidder.toNat + 88)

private theorem book (h : Layout c e r b) (ok : Budget s c e r b) {u : SvmState}
    (fr : MemStackOr s u (fun _ => False)) :
    ∃ t, Posted s c e r b t 0 ∧ t.stackSp = u.stackSp ∧ BeforeTokens b s t ∧
      ∀ tail : UInt64 → SolanaM Unit, (do
      CPI.zeroWords rd 0 (BidOff.size >>> 3)
      storeU32 rd BidOff.magic MAGIC_CLOSED
      let rent ← AccountView.lamports r
      let wallet ← AccountView.lamports b
      AccountView.setLamports b (← checkedAdd64 wallet rent)
      AccountView.setLamports r 0
      let n ← checkedAdd64 (← loadU64 e EpochOff.claimedBids) bid
      SolanaM.require (n ≤ total) Err.arithmeticOverflow
      storeU64 e EpochOff.claimedBids n
      if amount > 0 then do
        let q ← checkedAdd64 (← loadU64 e EpochOff.claimedQuote) amount
        let budget ← loadU64 e EpochOff.quotePaid
        SolanaM.require (q ≤ budget) Err.arithmeticOverflow
        storeU64 e EpochOff.claimedQuote q
        let rem ← checkedSub64 (← loadU64 c RewOff.pendingClaims) amount Err.arithmeticOverflow
        storeU64 c RewOff.pendingClaims rem
        tail n
      else tail n) u = tail nextBids t := by
  obtain ⟨lo, ce, er, rb, hi⟩ := h
  have nv : (rd).toNat = r.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have fit : (rd).toNat + 0 + 15 * 8 < 2 ^ 64 := by omega
  obtain ⟨⟨⟩, z, zero, sp, _⟩ := fwd_zeroWords rd 0 (BidOff.size >>> 3) u fit
  have zm : MemStackOr u z (inSpan rd BidOff.size) := by
    have mz := zero.mem
    rw [u64_add_0] at mz
    exact mz
  obtain ⟨w, hw⟩ : ∃ w, w = z.writeU32 (rd + BidOff.magic) MAGIC_CLOSED := ⟨_, rfl⟩
  have rw1 : w.readU64 cl = s.readU64 cl := by svm_frame_close
  have rw2 : w.readU64 bl = s.readU64 bl := by svm_frame_close
  obtain ⟨y, hy, top⟩ := word w b ABI.accLamportsOffset (s.readU64 bl + s.readU64 cl)
  obtain ⟨v, hv, clear⟩ := word y r ABI.accLamportsOffset 0
  have bids : v.readU64 (e + EpochOff.claimedBids) = taken := by svm_frame_close
  obtain ⟨k, hk, putBids⟩ := word v e EpochOff.claimedBids nextBids
  have quote : k.readU64 (e + EpochOff.claimedQuote) = prior := by svm_frame_close
  have budget : k.readU64 (e + EpochOff.quotePaid) = paid := by svm_frame_close
  obtain ⟨j, hj, putPaid⟩ := word k e EpochOff.claimedQuote nextPaid
  have avail : j.readU64 (c + RewOff.pendingClaims) = pending := by svm_frame_close
  obtain ⟨t, ht, putPending⟩ := word j c RewOff.pendingClaims (pending - amount)
  refine ⟨t, ?_, ?_, ?_, fun _ => ?_⟩
  · constructor
    all_goals try simp only [UInt64.add_zero, UInt64.sub_zero]
    all_goals svm_frame_close
  · subst t j k v y w
    exact sp
  · unfold BeforeTokens
    svm_frame_close
  · obtain ⟨bf, bc⟩ := add_budget ok.bidCap
    obtain ⟨qf, qc⟩ := add_budget ok.quoteCap
    have enough := Nat.le_trans (Nat.le_add_right _ _) ok.pendingCap
    have stamp : storeU32 rd BidOff.magic MAGIC_CLOSED z = .ok () w := hw.symm ▸ rfl
    unfold storeU64 at top clear
    simp only [AccountView.setLamports, bind_ok zero.run, bind_ok stamp, bind_ok (fwd_lamports _ w).run,
      rw1, rw2, bind_ok (fwd_checkedAdd64 _ _ w ok.refund).run, bind_ok top, bind_ok clear,
      bind_ok (fwd_loadU64 _ _ _).run, bids, bind_ok (fwd_checkedAdd64 _ _ v bf).run,
      bind_ok (require_succeeds _ _ _ (decide_eq_true bc)), bind_ok putBids, ite_eq_left ok.pay,
      quote, bind_ok (fwd_checkedAdd64 _ _ k qf).run, budget,
      bind_ok (require_succeeds _ _ _ (decide_eq_true qc)), bind_ok putPaid, avail,
      bind_ok (fwd_checkedSub64 _ _ _ j enough).run, bind_ok putPending]

private theorem sweep (h : Layout c e r b) (ok : Budget s c e r b) {u : SvmState}
    (start : Posted s c e r b u 0) :
    ∃ t, Posted s c e r b t dust ∧ t.stackSp = u.stackSp ∧ BeforeTokens b u t ∧
      ∀ tail : SolanaM Unit, (do
      if total > 0 && nextBids == total then
        let claimed ← loadU64 e EpochOff.claimedQuote
        let q ← loadU64 e EpochOff.quotePaid
        let left ← checkedSub64 q claimed Err.arithmeticOverflow
        if left > 0 then
          let rem ← checkedSub64 (← loadU64 c RewOff.pendingClaims) left Err.arithmeticOverflow
          let roll ← checkedAdd64 (← loadU64 c RewOff.rolloverQuote) left
          storeU64 c RewOff.pendingClaims rem
          storeU64 c RewOff.rolloverQuote roll
          storeU64 e EpochOff.claimedQuote q
      tail) u = tail t := by
  have pos := UInt64.lt_of_lt_of_le ok.positive
    (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_add_left _ _) ok.bidCap))
  by_cases last : (nextBids == total) = true
  case neg =>
    have nil : dust = 0 := ite_eq_right last
    refine ⟨u, nil.symm ▸ start, rfl, .refl _ _, fun _ => ?_⟩
    exact congrFun (ite_eq_right (by simp [last])) _
  have due : dust = paid - nextPaid := ite_eq_left last
  have active : (decide (total > 0) && nextBids == total) = true := by simp [last, pos]
  have spent := (add_budget ok.quoteCap).2
  have charge : (dust).toNat ≤ (pending - amount).toNat := by
    have enough := ok.pendingCap
    rw [u64_sub_toNat_noWrap (by omega)]
    omega
  have post : u.readU64 (e + EpochOff.claimedQuote) = nextPaid := start.quote.trans (UInt64.add_zero _)
  have rem : u.readU64 (c + RewOff.pendingClaims) = pending - amount := start.remaining.trans (UInt64.sub_zero _)
  have roll : u.readU64 (c + RewOff.rolloverQuote) = reserve := start.rollover.trans (UInt64.add_zero _)
  suffices step : ∃ t, Posted s c e r b t dust ∧ t.stackSp = u.stackSp ∧ BeforeTokens b u t ∧
      ∀ tail : SolanaM Unit,
      (if dust > 0 then do
        let d ← checkedSub64 (← loadU64 c RewOff.pendingClaims) dust Err.arithmeticOverflow
        let q ← checkedAdd64 (← loadU64 c RewOff.rolloverQuote) dust
        storeU64 c RewOff.pendingClaims d
        storeU64 c RewOff.rolloverQuote q
        storeU64 e EpochOff.claimedQuote paid
        tail
      else tail) u = tail t by
    obtain ⟨t, posted, sp, fr, run⟩ := step
    refine ⟨t, posted, sp, fr, fun _ => ?_⟩
    refine (congrFun (ite_eq_left active) _).trans ?_
    iterate 2 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
    rw [post, start.paidEq]
    refine (bind_ok (fwd_checkedSub64 _ _ _ _ (UInt64.le_iff_toNat_le.mp spent)).run).trans ?_
    rw [← due]
    exact run _
  by_cases extra : dust > 0
  case neg =>
    have nil := UInt64.le_zero_iff.mp (UInt64.not_lt.mp extra)
    exact ⟨u, nil.symm ▸ start, rfl, .refl _ _, fun _ => congrFun (ite_eq_right extra) _⟩
  obtain ⟨lo, ce, er, rb, hi⟩ := h
  obtain ⟨v, hv, p⟩ := word u c RewOff.pendingClaims (pending - amount - dust)
  obtain ⟨w, hw, q⟩ := word v c RewOff.rolloverQuote (reserve + dust)
  obtain ⟨t, ht, z⟩ := word w e EpochOff.claimedQuote paid
  refine ⟨t, ?_, ?_, ?_, fun _ => ?_⟩
  · have done : nextPaid + dust = paid := by
      rw [due, UInt64.add_comm, UInt64.sub_add_cancel]
    refine ⟨Eq.trans ?_ start.dead, Eq.trans ?_ start.closed, Eq.trans ?_ start.refund, Eq.trans ?_ start.bids,
      ?_, ?_, ?_, Eq.trans ?_ start.paidEq, Eq.trans ?_ start.decimals, Eq.trans ?_ start.bump⟩
    all_goals try rw [done]
    all_goals svm_frame_close
  · subst t w v
    rfl
  · unfold BeforeTokens
    svm_frame_close
  · simp only [ite_eq_left extra, bind_ok (fwd_loadU64 _ _ u).run, rem, roll,
      bind_ok (fwd_checkedSub64 _ _ _ u charge).run, bind_ok (fwd_checkedAdd64 _ _ u ok.rollover).run,
      bind_ok p, bind_ok q, bind_ok z]

private theorem divide (ok : Budget s c e r b) (room : StackRoom s 457) :
    ∃ u, Math.mulDiv64 pot bid (total + virt) s = .ok amount u ∧
      MemStackOr s u (fun _ => False) ∧ StackRoom u 449 := by
  have denominator := u64_add_toNat_noWrap ok.denom
  have pos := UInt64.lt_iff_toNat_lt.mp ok.positive
  have bounded := ok.bidCap
  have nz : (total).toNat + (virt).toNat ≠ 0 := by omega
  have ne : total + virt ≠ 0 := by
    intro eq
    rw [eq] at denominator
    exact nz denominator.symm
  have fit := Nat.lt_of_le_of_lt
    (floorMulDiv_le_left (pot).toNat (bid).toNat (total + virt).toNat (by omega)) (pot).toNat_lt
  have md := ExitViewAuto.fwd_md pot bid (total + virt) s ne fit (room.mono (by decide))
  refine ⟨_, ?_, md.1.mem, md.2.2.1 449 room⟩
  have eq : amount = UInt64.ofNat (floorMulDiv (pot).toNat (bid).toNat (total + virt).toNat) := by
    simp only [payout, batchPayoutNat, nz, ite_false, denominator, floorMulDiv]
  rw [eq]
  exact md.1.run

private theorem Posted.after_transfer {u t : SvmState} {src dst : AccountView}
    (h : Layout c e r b) (loSrc : b.toNat + 88 ≤ src.toNat) (loDst : b.toNat + 88 ≤ dst.toNat)
    (srcMem : inAccMem src 253) (dstMem : inAccMem dst 253)
    (p : Posted s c e r b u dust) (fr : MemStackOr u t (transferBalanceWrites src dst)) :
    Posted s c e r b t dust := by
  obtain ⟨lo, ce, er, rb, hi⟩ := h
  unfold transferBalanceWrites at fr
  refine ⟨Eq.trans ?_ p.dead, Eq.trans ?_ p.closed, Eq.trans ?_ p.refund, Eq.trans ?_ p.bids,
    Eq.trans ?_ p.quote, Eq.trans ?_ p.remaining, Eq.trans ?_ p.rollover, Eq.trans ?_ p.paidEq,
    Eq.trans ?_ p.decimals, Eq.trans ?_ p.bump⟩
  all_goals svm_frame_close

variable {i : Ptr} {specs : List SerializedAccSpec} {width : UInt64}

local notation "acc" => accPtr i specs
local notation "cfg" => dataPtr (acc 0)
local notation "ep" => dataPtr (acc 1)
local notation "receipt" => dataPtr (acc 2)
local notation "prog" => afterAccsPtr i specs + 8 + width
local notation "qty" => payout s ep (acc 2)
local notation "dp" => s.readU8 (cfg + RewOff.quoteDecimals)
local notation "nonce" => s.readU8 (cfg + RewOff.pdaBump)

variable (s i specs width) in
structure Ready : Prop where
  valid : ValidSerializedInput s i specs width
  count : 9 ≤ specs.length
  nd : ∀ j (hj : j < 9), (specs[j]'(Nat.lt_of_lt_of_le hj count)).isDup = false
  signer : (s.readU8 (acc 3 + ABI.accIsSignerOffset) != 0) = true
  wr : ∀ j, j < 4 → (s.readU8 (acc j + ABI.accIsWritableOffset) != 0) = true
  own : ∀ j, j < 3 → readPubkey s (ownerPtr (acc j)) = readPubkey s prog
  distinctBidder : accKey s (acc 2) ≠ accKey s (acc 3)
  cfgLen : s.readU64 (acc 0 + ABI.accDataLenOffset) = RewOff.size
  cfgMagic : s.readU32 (cfg + RewOff.magic) = MAGIC_REWARD
  epLen : s.readU64 (acc 1 + ABI.accDataLenOffset) = EpochOff.size
  epMagic : s.readU32 (ep + EpochOff.magic) = MAGIC_EPOCH
  epCfg : readPubkey s (ep + EpochOff.cfg) = accKey s (acc 0)
  settled : s.readU8 (ep + EpochOff.settled) = 1
  recLen : s.readU64 (acc 2 + ABI.accDataLenOffset) = BidOff.size
  recMagic : s.readU32 (receipt + BidOff.magic) = MAGIC_BID
  recCfg : readPubkey s (receipt + BidOff.cfg) = accKey s (acc 0)
  recEpoch : readPubkey s (receipt + BidOff.epochAcc) = accKey s (acc 1)
  recBidder : readPubkey s (receipt + BidOff.bidder) = accKey s (acc 3)
  epochId : s.readU64 (receipt + BidOff.epochId) = s.readU64 (ep + EpochOff.epochId)
  vault : accKey s (acc 5) = readPubkey s (cfg + RewOff.quoteVault)
  mint : accKey s (acc 7) = readPubkey s (cfg + RewOff.quoteMint)
  distinctSrc : accKey s (acc 5) ≠ accKey s (acc 6)
  token : accKey s (acc 8) = splTokenProgId ∨ accKey s (acc 8) = splToken2022ProgId
  mintOwn : accOwner s (acc 7) = accKey s (acc 8)
  vaultOwn : accOwner s (acc 5) = accKey s (acc 8)
  bounds : Layout cfg ep (acc 2) (acc 3)
  budget : Budget s cfg ep (acc 2) (acc 3)
  room : StackRoom s 457

variable (s i specs) in
abbrev AtTransfer (v : SvmState) : Prop :=
  Posted s cfg ep (acc 2) (acc 3) v (finalDust s ep (acc 2)) ∧ BeforeTokens (acc 3) s v ∧
  StackRoom v 449 ∧ handleClaimQuote i s = (do
    CPI.tokenTransferCheckedSigned (acc 8) (acc 5) (acc 7) (acc 6) (acc 4) qty dp TAG_REW_AUTH (keyPtr (acc 0)) nonce
    log64 EVT_CLAIM_QUOTE (s.readU64 (ep + EpochOff.epochId)) (s.readU64 (receipt + BidOff.amount))
      qty (← loadU64 ep EpochOff.claimedQuote)) v

/-- Starting with the serialized input, reduce the handler to the signed transfer and final log. -/
theorem claim_reaches_transfer (h : Ready s i specs width) : ∃ v, AtTransfer s i specs v := by
  obtain ⟨u, md, fr, room⟩ := divide h.budget h.room
  obtain ⟨t, start, sp, kept, charge⟩ := book h.bounds h.budget fr
  obtain ⟨v, posted, vs, safe, rollover⟩ := sweep h.bounds h.budget start
  have buffer : StackRoom v 449 := by
    rw [StackRoom, vs, sp]
    exact room
  refine ⟨v, posted, kept.trans_same safe, buffer, ?_⟩
  have count : UInt64.ofNat specs.length ≥ 9 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.valid.lenLt64]
    exact h.count
  have nc (j : Nat) (hj : j < 8) : AccountView.nextCursor (acc j) s = .ok (acc (j + 1)) s :=
    h.valid.nextCursor_at (Nat.le_trans (by omega) h.count)
  have nd (j : Nat) (hj : j < 9) : RewardModule.requireNonDup (acc j) s = .ok () s :=
    h.valid.requireNonDup_at (Nat.lt_of_lt_of_le hj h.count) (h.nd _ hj) _
  have cfgOk : checkRewardCfg (acc 0) prog s = .ok () s := by
    unfold checkRewardCfg
    refine (sameKey (h.own 0 (by decide))).trans ?_
    refine (bind_ok (fwd_dataLen _ _).run).trans ?_
    refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.cfgLen))).trans ?_
    refine (bind_ok (fwd_loadU32 _ _ _).run).trans ?_
    exact require_succeeds _ _ _ (beq_iff_eq.mpr h.cfgMagic)
  have epochOk : checkEpochAcc (acc 1) (acc 0) prog s = .ok () s := by
    unfold checkEpochAcc
    refine (sameKey (h.own 1 (by decide))).trans ?_
    refine (bind_ok (fwd_dataLen _ _).run).trans ?_
    refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.epLen))).trans ?_
    refine (bind_ok (fwd_loadU32 _ _ _).run).trans ?_
    refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.epMagic))).trans ?_
    refine (bind_ok (fwd_pubkeyEq _ _ _).run).trans ?_
    exact require_succeeds _ _ _ (decide_eq_true h.epCfg)
  have tok := (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff (acc 8) PErr.invalidTokenProg s s).mpr
    ⟨rfl, h.token⟩
  have positive := UInt64.lt_of_lt_of_le h.budget.positive
    (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_add_left _ _) h.budget.bidCap))
  unfold handleClaimQuote
  refine (bind_ok h.valid.parseIxOnly_valid).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true count))).trans ?_
  iterate 8 refine (bind_ok (nc _ (by decide))).trans ?_
  iterate 9 refine (bind_ok (nd _ (by decide))).trans ?_
  refine (checked (fwd_isSigner _ _) h.signer).trans ?_
  iterate 4 refine (checked (fwd_isWritable _ _) (h.wr _ (by decide))).trans ?_
  refine (distinct h.distinctBidder).trans ?_
  refine (bind_ok cfgOk).trans ?_
  refine (bind_ok epochOk).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.settled))).trans ?_
  refine (sameKey (h.own 2 (by decide))).trans ?_
  refine (bind_ok (fwd_dataLen _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.recLen))).trans ?_
  refine (bind_ok (fwd_loadU32 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.recMagic))).trans ?_
  refine (sameKey h.recCfg).trans ?_
  refine (sameKey h.recEpoch).trans ?_
  refine (sameKey h.recBidder).trans ?_
  iterate 2 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.epochId))).trans ?_
  refine (sameKey h.vault).trans ?_
  refine (sameKey h.mint).trans ?_
  refine (distinct h.distinctSrc).trans ?_
  refine (bind_ok tok).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ h.mintOwn).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ h.vaultOwn).run).trans ?_
  iterate 4 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (congrFun (ite_eq_left ?_) _).trans ?_
  · rw [Bool.and_eq_true]
    exact ⟨decide_eq_true h.budget.positive, decide_eq_true positive⟩
  refine (bind_ok (fwd_checkedAdd64 _ _ _ h.budget.denom).run).trans ?_
  refine (bind_ok md).trans ?_
  refine (charge _).trans ?_
  refine (rollover _).trans ?_
  refine (congrFun (ite_eq_left h.budget.pay) _).trans ?_
  iterate 2 refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  rw [posted.decimals, posted.bump]

variable (s i specs) in
/-- Classic SPL input and signer facts at the exact transfer state, with the two token slots
    outside the writable reward records. -/
structure SplReady (v : SvmState) : Prop where
  src : (acc 3).toNat + 88 ≤ (acc 5).toNat
  dst : (acc 3).toNat + 88 ≤ (acc 6).toNat
  seed : inAccMem (keyPtr (acc 0)) 32
  caller : v.callerProgramId.length = 32
  signer : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (accKey v (acc 0)) nonce) v.callerProgramId =
    pubkeyToBytes (accKey v (acc 4))
  curve : ConcreteIsOffCurvePda (accKey v (acc 4))
  transfer : TransferInputsGeneral v (acc 8) (acc 5) (acc 7) (acc 6) (acc 4) qty dp

variable (s i specs width) in
abbrev Paid : Prop :=
  ∃ t post, handleClaimQuote i s = .ok () post ∧
    (1 ≤ width.toNat → s.readU8 (afterAccsPtr i specs + 8) = 4 → RewardModule.dispatch i s = .ok () post) ∧
    Posted s cfg ep (acc 2) (acc 3) post (finalDust s ep (acc 2)) ∧
    splBalance post (acc 5) = splBalance s (acc 5) - qty ∧
    splBalance post (acc 6) = splBalance s (acc 6) + qty ∧
    log64 EVT_CLAIM_QUOTE (s.readU64 (ep + EpochOff.epochId)) (s.readU64 (receipt + BidOff.amount))
      qty (s.readU64 (ep + EpochOff.claimedQuote) + qty + finalDust s ep (acc 2)) t = .ok () post

private theorem paid_of_transfer {v : SvmState} (h : Ready s i specs width) (site : AtTransfer s i specs v)
    (spl : SplReady s i specs v) : Paid s i specs width := by
  obtain ⟨posted, fr, room, eq⟩ := site
  obtain ⟨t, transfer, effect⟩ := tokenTransferCheckedSigned_exec_ok_general
    (tag := TAG_REW_AUTH) (bump := nonce) spl.transfer room spl.seed spl.caller spl.signer spl.curve
  have balance {tok : Ptr} (later : (acc 3).toNat + 88 ≤ tok.toNat) (mem : inAccMem tok 253) :
      splBalance v tok = splBalance s tok := by
    unfold splBalance BeforeTokens at *
    svm_frame_close
  have final := posted.after_transfer h.bounds spl.src spl.dst spl.transfer.sourceSpan spl.transfer.destSpan
    effect.memory
  have logged := (fwd_log64 EVT_CLAIM_QUOTE (s.readU64 (ep + EpochOff.epochId))
    (s.readU64 (receipt + BidOff.amount)) qty (t.readU64 (ep + EpochOff.claimedQuote)) t)
  have run := eq.trans ((bind_ok transfer).trans ((bind_ok (fwd_loadU64 _ _ _).run).trans logged.run))
  refine ⟨t, _, run, ?_, posted.after_transfer h.bounds spl.src spl.dst spl.transfer.sourceSpan
    spl.transfer.destSpan (effect.memory.trans_same (logged.mem.weaken fun _ hf => hf.elim)), ?_, ?_, ?_⟩
  · intro len op
    have tag : CheckedDispatch.OpcodeInput 4 i s := ⟨_, _, _, _, h.valid.parseIxOnly_valid, len, op⟩
    exact (TypedCertifiedRewardModule.dispatch_eq_of_opcode tag).trans run
  · rw [← balance spl.src spl.transfer.sourceSpan]
    exact effect.sourceBalance
  · rw [← balance spl.dst spl.transfer.destSpan]
    exact effect.destBalance
  · rw [← final.quote]
    exact logged.run

/-- The claim reaches the signed transfer. Under the classic SPL conditions at that point the
    transfer succeeds, preserves the receipt close and counter effects, and emits the final log. -/
theorem paying_claim (h : Ready s i specs width) :
    ∃ v, AtTransfer s i specs v ∧ (SplReady s i specs v → Paid s i specs width) := by
  obtain ⟨v, site⟩ := claim_reaches_transfer h
  exact ⟨v, site, paid_of_transfer h site⟩

end Percolator.Verify.PromiseRewardClaimFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseRewardClaimFwd."
