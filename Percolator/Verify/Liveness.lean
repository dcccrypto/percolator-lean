/-
  Percolator.Verify.Liveness
  **P7 (Handler-Level & Chain-Level Active/Flat Single-Tx Withdrawal Liveness via `defaultCpiHandler`
        & `executeChainTxn` / `ChainLiveness.sanitized_singleIx_liveness`)**,
  **P8 (Bounded Outage Exit: Constructive `Op 14`, Strict OI Drop `Op 15`, Constructive `Op 16`
        with v2 Simplified `sweepResolvedDust`, `≤ oi₀ + 4` Real `Program.dispatch` Trace)**, and
  **4c (Cross-Market Noninterference via `LeanSVM.Verify.ReadsWithin`)**:

  Updated for 100%-trade-fees-to-rewards compact ABI (`MktOff.size = 400`,
  `MktOff.rewardAccrued = 304`, `MktOff.rewardRecipient = 312`, `MktOff.insFronted = 360`,
  `MktOff.insuranceAuth = 368`) and slimmed onto
  `LeanSVM.Verify.ChainLiveness`, `DoStep`, `MathSpecs`, and `SplTokenSpecs`.
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.Verify.T2OutflowAuth

namespace Percolator.Verify.Liveness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness
open LeanSVM.Input
open Percolator
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: REAL `Program.dispatch` TRACE (`ChainLiveness.DispatchTrace`) & `DoStep` HELPERS
    =========================================================================== -/

/-- Genuine multi-transaction trace executing ACTUAL compiled `Percolator.Program.dispatch`
    at every step, interleaved with zero-cost non-decreasing slot advances (`tick`). -/
abbrev DispatchTrace := LeanSVM.Verify.ChainLiveness.DispatchTrace Program.dispatch

abbrev DispatchTrace.singleTx := @LeanSVM.Verify.ChainLiveness.DispatchTrace.single Program.dispatch

-- Compact forward/backward `SolanaM` step combinators built on `LeanSVM.Verify.DoStep`:
private theorem step_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β} {s s1 s' : SvmState}
    (hm : m s = .ok a s1) (hf : f a s1 = .ok b s') : (m >>= f) s = .ok b s' :=
  (do_bind_ok_iff ..).mpr ⟨a, s1, hm, hf⟩

private theorem step_ld8 {β : Type} {p o : UInt64} {f : UInt8 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU8 (p + o)) s = .ok b s') : (loadU8 p o >>= f) s = .ok b s' :=
  step_ok ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) hf

private theorem step_ld32 {β : Type} {p o : UInt64} {f : UInt32 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU32 (p + o)) s = .ok b s') : (loadU32 p o >>= f) s = .ok b s' :=
  step_ok ((loadU32_ok_iff ..).mpr ⟨rfl, rfl⟩) hf

private theorem step_ld64 {β : Type} {p o : UInt64} {f : UInt64 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU64 (p + o)) s = .ok b s') : (loadU64 p o >>= f) s = .ok b s' :=
  step_ok ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) hf

private theorem step_req {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hc : c = true) (hf : f () s = .ok b s') : (SolanaM.require c e >>= f) s = .ok b s' :=
  (do_require_bind_ok ..).mpr ⟨hc, hf⟩

private theorem step_st8 {β : Type} {p o : UInt64} {v : UInt8} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU8 (p + o) v) = .ok b s') : (storeU8 p o v >>= f) s = .ok b s' :=
  step_ok ((storeU8_ok_iff ..).mpr rfl) hf

private theorem step_st64 {β : Type} {p o v : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU64 (p + o) v) = .ok b s') : (storeU64 p o v >>= f) s = .ok b s' :=
  step_ok ((storeU64_ok_iff ..).mpr rfl) hf

private theorem peel_ld8 {β : Type} {p o : UInt64} {f : UInt8 → SolanaM β} {b : β} {s s' : SvmState}
    (h : (loadU8 p o >>= f) s = .ok b s') : f (s.readU8 (p + o)) s = .ok b s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, hl, k⟩; rcases do_readU8_ok hl with ⟨rfl, rfl⟩; exact k

private theorem peel_ld64 {β : Type} {p o : UInt64} {f : UInt64 → SolanaM β} {b : β} {s s' : SvmState}
    (h : (loadU64 p o >>= f) s = .ok b s') : f (s.readU64 (p + o)) s = .ok b s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, hl, k⟩; rcases do_readU64_ok hl with ⟨rfl, rfl⟩; exact k

-- Generic readback preservation above a cutoff `lo` (built on `DoStep.read*_eq_of_mem_eq_outside`):
private theorem readU32_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 4 ≤ 2 ^ 64) : s2.readU32 p = s1.readU32 p :=
  readU32_eq_of_mem_eq_outside hpNW (fun x hx => hEq x (Nat.le_of_not_lt hx)) (fun x hx => by unfold inSpan at hx; omega)

private theorem readU64_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 8 ≤ 2 ^ 64) : s2.readU64 p = s1.readU64 p :=
  readU64_eq_of_mem_eq_outside hpNW (fun x hx => hEq x (Nat.le_of_not_lt hx)) (fun x hx => by unfold inSpan at hx; omega)

private theorem readPubkey_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s2 p = readPubkey s1 p :=
  readPubkey_eq_of_mem_eq_outside hpNW (fun x hx => hEq x (Nat.le_of_not_lt hx)) (fun x hx => by unfold inSpan at hx; omega)

private theorem u64_add2 (p a b : UInt64) (h : p.toNat + a.toNat + b.toNat < 2 ^ 64) :
    p + a + b = p + (a + b) := by
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega),
      u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega),
      u64_add_toNat_noWrap (by omega)]; omega

/-! ===========================================================================
    SECTION 2: CONSTRUCTIVE SPL TOKEN v1 PDA-SIGNED CPI LIVENESS
               (Directly via `LeanSVM.Verify.defaultCpiHandler_splTransferChecked_succeeds`)
    =========================================================================== -/

private theorem memReadBytes_eq_of_mem_eq (m1 m2 : UInt64 → UInt8) (p : UInt64) (n : Nat)
    (hp : p.toNat + n ≤ 2 ^ 64) (hEq : ∀ x : UInt64, inSpanNat p n x → m1 x = m2 x) :
    memReadBytes m1 p n = memReadBytes m2 p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold memReadBytes; have h0 := hEq p ⟨Nat.le_refl _, by omega⟩
    cases k with
    | zero => simp [memReadBytes, h0]
    | succ k' =>
      have h1 : (p + 1).toNat = p.toNat + 1 := by have : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
      rw [h0, ih (p + 1) (by omega) (fun x hx => hEq x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]

private theorem memReadBytes_add (mem : UInt64 → UInt8) (p : UInt64) :
    ∀ n m : Nat, memReadBytes mem p (n + m) = memReadBytes mem p n ++ memReadBytes mem (p + UInt64.ofNat n) m
  | 0, m => by simp [memReadBytes]
  | n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [memReadBytes, List.cons_append, memReadBytes_add mem (p + 1) n m]
    congr 2; rw [u64_add_assoc]; congr 1
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega

private theorem memReadBytes_u32 (s : SvmState) (p : UInt64) (v : UInt32) (hr : s.readU32 p = v) :
    memReadBytes s.mem p 4 = u32ToLeBytes v := by
  subst hr; unfold memReadBytes memReadBytes memReadBytes memReadBytes memReadBytes u32ToLeBytes SvmState.readU32
  simp only [u64_add_assoc, show (1 : UInt64) + 1 = 2 from rfl, show (2 : UInt64) + 1 = 3 from rfl]
  have b1 : ∀ (a b c d : UInt8), ((a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24) >>> 8).toUInt8 = b := by
    intro a b c d; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 8 + k < 32 by omega, show ¬ (8 + k < 8) by omega, show 8 + k < 16 by omega, show 8 + k < 24 by omega]
  have b2 : ∀ (a b c d : UInt8), ((a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24) >>> 16).toUInt8 = c := by
    intro a b c d; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 16 + k < 32 by omega, show ¬ (16 + k < 8) by omega, show ¬ (16 + k < 16) by omega, show 16 + k < 24 by omega,
          BitVec.getLsbD_of_ge a.toBitVec (16 + k) (by omega), BitVec.getLsbD_of_ge b.toBitVec (16 + k - 8) (by omega)]
  have b3 : ∀ (a b c d : UInt8), ((a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24) >>> 24).toUInt8 = d := by
    intro a b c d; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 24 + k < 32 by omega, show ¬ (24 + k < 8) by omega, show ¬ (24 + k < 16) by omega, show ¬ (24 + k < 24) by omega,
          BitVec.getLsbD_of_ge a.toBitVec (24 + k) (by omega), BitVec.getLsbD_of_ge b.toBitVec (24 + k - 8) (by omega),
          BitVec.getLsbD_of_ge c.toBitVec (24 + k - 16) (by omega)]
  rw [u32_byte0, b1, b2, b3]

private theorem memReadBytes_u64 (s : SvmState) (p : UInt64) :
    memReadBytes s.mem p 8 = u64ToLeBytes (s.readU64 p) := by
  have hS := memReadBytes_add s.mem p 4 4
  simp only [show (4 : Nat) + 4 = 8 from rfl, show UInt64.ofNat 4 = 4 from rfl] at hS
  rw [hS, memReadBytes_u32 s p _ rfl, memReadBytes_u32 s (p + 4) _ rfl]
  unfold u32ToLeBytes u64ToLeBytes SvmState.readU64; simp only [List.cons_append, List.nil_append]
  have h32 : ∀ (lo hi : UInt32),
      let v : UInt64 := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
      v.toUInt32 = lo ∧ (v >>> 32).toUInt32 = hi := by
    intro lo hi; dsimp only; refine ⟨?_, ?_⟩
    · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i h; simp [h]
    · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i h
      simp [h, show ¬ (32 + i < 32) by omega, show 32 + i < 64 by omega]
  have hs : ∀ (v : UInt64),
      v.toUInt8 = v.toUInt32.toUInt8 ∧ (v >>> 8).toUInt8 = (v.toUInt32 >>> 8).toUInt8 ∧
      (v >>> 16).toUInt8 = (v.toUInt32 >>> 16).toUInt8 ∧ (v >>> 24).toUInt8 = (v.toUInt32 >>> 24).toUInt8 ∧
      (v >>> 32).toUInt8 = (v >>> 32).toUInt32.toUInt8 ∧ (v >>> 40).toUInt8 = ((v >>> 32).toUInt32 >>> 8).toUInt8 ∧
      (v >>> 48).toUInt8 = ((v >>> 32).toUInt32 >>> 16).toUInt8 ∧ (v >>> 56).toUInt8 = ((v >>> 32).toUInt32 >>> 24).toUInt8 := by
    intro v; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega,
            show 32 + (8 + i) = 40 + i by omega, show 32 + (16 + i) = 48 + i by omega, show 32 + (24 + i) = 56 + i by omega] )
  have hL := hs ((s.readU32 p).toUInt64 ||| ((s.readU32 (p + 4)).toUInt64 <<< 32))
  have hP := h32 (s.readU32 p) (s.readU32 (p + 4))
  rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2, hP.1, hP.2]

private theorem memReadBytes_pubkey (s : SvmState) (p : UInt64) :
    memReadBytes s.mem p 32 = pubkeyToBytes (readPubkey s p) := by
  have h1 := memReadBytes_add s.mem p 8 24; have h2 := memReadBytes_add s.mem (p + 8) 8 16
  have h3 := memReadBytes_add s.mem (p + 16) 8 8
  simp only [show (8 : Nat) + 24 = 32 from rfl, show (8 : Nat) + 16 = 24 from rfl, show (8 : Nat) + 8 = 16 from rfl,
    show UInt64.ofNat 8 = 8 from rfl, u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl,
    show (16 : UInt64) + 8 = 24 from rfl] at h1 h2 h3
  rw [h1, h2, h3, memReadBytes_u64 s p, memReadBytes_u64 s (p + 8),
      memReadBytes_u64 s (p + 16), memReadBytes_u64 s (p + 24)]
  simp only [pubkeyToBytes, readPubkey, List.append_assoc]

private theorem writeMeta_total (p : Ptr) (a : AccountView) (w sg : UInt8) (s : SvmState) :
    ∃ s', CPI.writeMeta p a w sg s = .ok () s' := ⟨_, rfl⟩
private theorem writeAccountInfo_total (p : Ptr) (a : AccountView) (s : SvmState) :
    ∃ s', CPI.writeAccountInfo p a s = .ok () s' := ⟨_, rfl⟩
private theorem writeInstruction_total (p pk mp nm dp dl : UInt64) (s : SvmState) :
    ∃ s', CPI.writeInstruction p pk mp nm dp dl s = .ok () s' := ⟨_, rfl⟩

/-- Modular spec for the 104-byte PDA-3 signer-seeds + `accs4` stack buffer written by `CPI.tokenTransferCheckedSigned`. -/
private theorem writePda3Sbuf_spec
    (s : SvmState) (src mint dst auth : AccountView) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8)
    (hSpLo : 104 ≤ s.stackSp.toNat) :
    let sbuf := s.stackSp - 104; let seedBuf := sbuf + 32; let seedsArr := sbuf + 40; let signersArr := sbuf + 88
    ∃ stSbuf : SvmState,
      (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (sEnd : SvmState),
        k sbuf signersArr stSbuf = .ok r sEnd →
        (do let sb ← stackAlloc 104
            storeU64 sb 0 src; storeU64 sb 8 mint; storeU64 sb 16 dst; storeU64 sb 24 auth
            let sB := sb + 32; let sA := sb + 40; let sg := sb + 88
            storeU32 sB 0 tagU32; storeU8 sB 4 bump
            storeU64 sA 0 sB; storeU64 sA 8 4; storeU64 sA 16 keySeedPtr
            storeU64 sA 24 32; storeU64 sA 32 (sB + 4); storeU64 sA 40 1
            storeU64 sg 0 sA; storeU64 sg 8 3; k sb sg) s = .ok r sEnd) ∧
      stSbuf.stackSp = sbuf ∧ stSbuf.cpiHandler = s.cpiHandler ∧
      stSbuf.callerProgramId = s.callerProgramId ∧ stSbuf.txDataAllocated = s.txDataAllocated ∧
      stSbuf.readU64 (sbuf + 0) = src ∧ stSbuf.readU64 (sbuf + 8) = mint ∧
      stSbuf.readU64 (sbuf + 16) = dst ∧ stSbuf.readU64 (sbuf + 24) = auth ∧
      stSbuf.readU32 seedBuf = tagU32 ∧ stSbuf.mem (seedBuf + 4) = bump ∧
      stSbuf.readU64 (seedsArr + 0) = seedBuf ∧ stSbuf.readU64 (seedsArr + 8) = 4 ∧
      stSbuf.readU64 (seedsArr + 16) = keySeedPtr ∧ stSbuf.readU64 (seedsArr + 24) = 32 ∧
      stSbuf.readU64 (seedsArr + 32) = seedBuf + 4 ∧ stSbuf.readU64 (seedsArr + 40) = 1 ∧
      stSbuf.readU64 (signersArr + 0) = seedsArr ∧ stSbuf.readU64 (signersArr + 8) = 3 ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 104 x → stSbuf.mem x = s.mem x) := by
  intro sbuf seedBuf seedsArr signersArr
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hSbufNat : sbuf.toNat = s.stackSp.toNat - 104 := u64_sub_toNat_noWrap (by omega)
  have hSpLt := s.stackSp.toNat_lt
  have hOff : ∀ c : UInt64, c.toNat ≤ 104 → (sbuf + c).toNat = sbuf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hNW : ∀ c : UInt64, c.toNat + 8 ≤ 104 → (sbuf + c).toNat + 8 ≤ 2 ^ 64 :=
    fun c hc => by rw [hOff c (by omega)]; omega
  have hAdd : ∀ a b : UInt64, a.toNat + b.toNat ≤ 104 → sbuf + a + b = sbuf + (a + b) :=
    fun a b hab => u64_add2 sbuf a b (by omega)
  have e32 : seedBuf + 0 = sbuf + 32 := hAdd 32 0 (by decide)
  have e36 : seedBuf + 4 = sbuf + 36 := hAdd 32 4 (by decide)
  have e40 : seedsArr + 0 = sbuf + 40 := hAdd 40 0 (by decide)
  have e48 : seedsArr + 8 = sbuf + 48 := hAdd 40 8 (by decide)
  have e56 : seedsArr + 16 = sbuf + 56 := hAdd 40 16 (by decide)
  have e64 : seedsArr + 24 = sbuf + 64 := hAdd 40 24 (by decide)
  have e72 : seedsArr + 32 = sbuf + 72 := hAdd 40 32 (by decide)
  have e80 : seedsArr + 40 = sbuf + 80 := hAdd 40 40 (by decide)
  have e88 : signersArr + 0 = sbuf + 88 := hAdd 88 0 (by decide)
  have e96 : signersArr + 8 = sbuf + 96 := hAdd 88 8 (by decide)
  let s0  : SvmState := { s with stackSp := sbuf }
  let s1  := s0.writeU64  (sbuf + 0)  src;         let s2  := s1.writeU64  (sbuf + 8)  mint
  let s3  := s2.writeU64  (sbuf + 16) dst;         let s4  := s3.writeU64  (sbuf + 24) auth
  let s5  := s4.writeU32  (sbuf + 32) tagU32;      let s6  := s5.writeU8   (sbuf + 36) bump
  let s7  := s6.writeU64  (sbuf + 40) seedBuf;     let s8  := s7.writeU64  (sbuf + 48) 4
  let s9  := s8.writeU64  (sbuf + 56) keySeedPtr;  let s10 := s9.writeU64  (sbuf + 64) 32
  let s11 := s10.writeU64 (sbuf + 72) (seedBuf + 4); let s12 := s11.writeU64 (sbuf + 80) 1
  let s13 := s12.writeU64 (sbuf + 88) seedsArr;    let s14 := s13.writeU64 (sbuf + 96) 3
  have hW64 : ∀ (st : SvmState) (c v x : UInt64), c.toNat + 8 ≤ 104 →
      (x.toNat < sbuf.toNat + c.toNat ∨ sbuf.toNat + c.toNat + 8 ≤ x.toNat) →
      (st.writeU64 (sbuf + c) v).mem x = st.mem x := fun st c v x hc hsep =>
    mem_writeU64_outside_span st (sbuf + c) x v (hNW c hc)
      (fun hin => by have := hin.1; have := hin.2; rw [hOff c (by omega)] at *; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hW32 : ∀ (st : SvmState) (v : UInt32) (x : UInt64), (x.toNat < sbuf.toNat + 32 ∨ sbuf.toNat + 36 ≤ x.toNat) →
      (st.writeU32 (sbuf + 32) v).mem x = st.mem x := fun st v x hsep =>
    mem_writeU32_outside st (sbuf + 32) x v (by rw [hOff 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
      (fun hin => by have := hin.1; have := hin.2; rw [hOff 32 (by decide)] at *; have : (32 : UInt64).toNat = 32 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega)
  have hW8 : ∀ (st : SvmState) (v : UInt8) (x : UInt64), x.toNat ≠ sbuf.toNat + 36 →
      (st.writeU8 (sbuf + 36) v).mem x = st.mem x := fun st v x hne =>
    mem_writeU8_ne st (sbuf + 36) x v (fun heq => hne (by rw [heq, hOff 36 (by decide)]; rfl))
  have hP96 : ∀ x, x.toNat < sbuf.toNat + 96 → s14.mem x = s13.mem x := fun x hx => hW64 _ 96 _ x (by decide) (Or.inl hx)
  have hP88 : ∀ x, x.toNat < sbuf.toNat + 88 → s14.mem x = s12.mem x := fun x hx => (hP96 x (by omega)).trans (hW64 _ 88 _ x (by decide) (Or.inl hx))
  have hP80 : ∀ x, x.toNat < sbuf.toNat + 80 → s14.mem x = s11.mem x := fun x hx => (hP88 x (by omega)).trans (hW64 _ 80 _ x (by decide) (Or.inl hx))
  have hP72 : ∀ x, x.toNat < sbuf.toNat + 72 → s14.mem x = s10.mem x := fun x hx => (hP80 x (by omega)).trans (hW64 _ 72 _ x (by decide) (Or.inl hx))
  have hP64 : ∀ x, x.toNat < sbuf.toNat + 64 → s14.mem x = s9.mem x  := fun x hx => (hP72 x (by omega)).trans (hW64 _ 64 _ x (by decide) (Or.inl hx))
  have hP56 : ∀ x, x.toNat < sbuf.toNat + 56 → s14.mem x = s8.mem x  := fun x hx => (hP64 x (by omega)).trans (hW64 _ 56 _ x (by decide) (Or.inl hx))
  have hP48 : ∀ x, x.toNat < sbuf.toNat + 48 → s14.mem x = s7.mem x  := fun x hx => (hP56 x (by omega)).trans (hW64 _ 48 _ x (by decide) (Or.inl hx))
  have hP40 : ∀ x, x.toNat < sbuf.toNat + 40 → s14.mem x = s6.mem x  := fun x hx => (hP48 x (by omega)).trans (hW64 _ 40 _ x (by decide) (Or.inl hx))
  have hP36 : ∀ x, x.toNat < sbuf.toNat + 36 → s14.mem x = s5.mem x  := fun x hx => (hP40 x (by omega)).trans (hW8 _ _ x (by omega))
  have hP32 : ∀ x, x.toNat < sbuf.toNat + 32 → s14.mem x = s4.mem x  := fun x hx => (hP36 x (by omega)).trans (hW32 _ _ x (Or.inl hx))
  have hP24 : ∀ x, x.toNat < sbuf.toNat + 24 → s14.mem x = s3.mem x  := fun x hx => (hP32 x (by omega)).trans (hW64 _ 24 _ x (by decide) (Or.inl hx))
  have hP16 : ∀ x, x.toNat < sbuf.toNat + 16 → s14.mem x = s2.mem x  := fun x hx => (hP24 x (by omega)).trans (hW64 _ 16 _ x (by decide) (Or.inl hx))
  have hP8  : ∀ x, x.toNat < sbuf.toNat + 8  → s14.mem x = s1.mem x  := fun x hx => (hP16 x (by omega)).trans (hW64 _ 8  _ x (by decide) (Or.inl hx))
  have hRd : ∀ (c : UInt64) (n : Nat) (st : SvmState), c.toNat = n → n + 8 ≤ 104 →
      (∀ x, x.toNat < sbuf.toNat + (n + 8) → s14.mem x = st.mem x) →
      s14.readU64 (sbuf + c) = st.readU64 (sbuf + c) := fun c n _ hc hn hP =>
    readU64_eq_of_memEqRange (hNW c (by omega)) (fun x hx => hP x (by have := hx.2; rw [hOff c (by omega), hc] at this; have : (8 : UInt64).toNat = 8 := rfl; omega))
  refine ⟨s14, ?_, rfl, rfl, rfl, rfl,
    (hRd 0  0  s1  rfl (by decide) hP8 ).trans (SvmState.readU64_writeU64_same _ _ _),
    (hRd 8  8  s2  rfl (by decide) hP16).trans (SvmState.readU64_writeU64_same _ _ _),
    (hRd 16 16 s3  rfl (by decide) hP24).trans (SvmState.readU64_writeU64_same _ _ _),
    (hRd 24 24 s4  rfl (by decide) hP32).trans (SvmState.readU64_writeU64_same _ _ _),
    (readU32_eq_of_memEqRange (a := sbuf + 32) (by rw [hOff 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
      (fun x hx => hP36 x (by have := hx.2; rw [hOff 32 (by decide)] at this; have : (32 : UInt64).toNat = 32 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega))).trans
      (readU32_writeU32_same _ _ _),
    by rw [e36, hP40 _ (by rw [hOff 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega)]; exact mem_writeU8_same _ _ _,
    by rw [e40]; exact (hRd 40 40 s7  rfl (by decide) hP48).trans (SvmState.readU64_writeU64_same _ _ _),
    by rw [e48]; exact (hRd 48 48 s8  rfl (by decide) hP56).trans (SvmState.readU64_writeU64_same _ _ _),
    by rw [e56]; exact (hRd 56 56 s9  rfl (by decide) hP64).trans (SvmState.readU64_writeU64_same _ _ _),
    by rw [e64]; exact (hRd 64 64 s10 rfl (by decide) hP72).trans (SvmState.readU64_writeU64_same _ _ _),
    by rw [e72]; exact (hRd 72 72 s11 rfl (by decide) hP80).trans (SvmState.readU64_writeU64_same _ _ _),
    by rw [e80]; exact (hRd 80 80 s12 rfl (by decide) hP88).trans (SvmState.readU64_writeU64_same _ _ _),
    by rw [e88]; exact (hRd 88 88 s13 rfl (by decide) hP96).trans (SvmState.readU64_writeU64_same _ _ _),
    by rw [e96]; exact SvmState.readU64_writeU64_same _ _ _, ?_⟩
  · intro α k r sEnd hk
    refine step_ok ((stackAlloc_ok_iff 104 sbuf s s0).mpr ⟨rfl, rfl⟩)
      (step_st64 (step_st64 (step_st64 (step_st64 ?_))))
    refine step_ok ((storeU32_ok_iff seedBuf 0 tagU32 () s4 s5).mpr (by dsimp only [s5]; rw [e32]))
      (step_ok ((storeU8_ok_iff seedBuf 4 bump () s5 s6).mpr (by dsimp only [s6]; rw [e36]))
      (step_ok ((storeU64_ok_iff seedsArr 0 seedBuf () s6 s7).mpr (by dsimp only [s7]; rw [e40]))
      (step_ok ((storeU64_ok_iff seedsArr 8 4 () s7 s8).mpr (by dsimp only [s8]; rw [e48]))
      (step_ok ((storeU64_ok_iff seedsArr 16 keySeedPtr () s8 s9).mpr (by dsimp only [s9]; rw [e56]))
      (step_ok ((storeU64_ok_iff seedsArr 24 32 () s9 s10).mpr (by dsimp only [s10]; rw [e64]))
      (step_ok ((storeU64_ok_iff seedsArr 32 (seedBuf + 4) () s10 s11).mpr (by dsimp only [s11]; rw [e72]))
      (step_ok ((storeU64_ok_iff seedsArr 40 1 () s11 s12).mpr (by dsimp only [s12]; rw [e80]))
      (step_ok ((storeU64_ok_iff signersArr 0 seedsArr () s12 s13).mpr (by dsimp only [s13]; rw [e88]))
      (step_ok ((storeU64_ok_iff signersArr 8 3 () s13 s14).mpr (by dsimp only [s14]; rw [e96])) hk)))))))))
  · intro x hx
    have hOut : x.toNat < sbuf.toNat ∨ sbuf.toNat + 104 ≤ x.toNat :=
      if h : x.toNat < sbuf.toNat then Or.inl h else Or.inr (Nat.le_of_not_lt fun h2 => hx ⟨Nat.le_of_not_lt h, h2⟩)
    have c : ∀ (k : UInt64) (n : Nat), k.toNat = n → n + 8 ≤ 104 →
        x.toNat < sbuf.toNat + k.toNat ∨ sbuf.toNat + k.toNat + 8 ≤ x.toNat := fun k n hk hn => by rcases hOut with h | h <;> omega
    rw [hW64 _ 96 _ x (by decide) (c 96 96 rfl (by decide)), hW64 _ 88 _ x (by decide) (c 88 88 rfl (by decide)),
        hW64 _ 80 _ x (by decide) (c 80 80 rfl (by decide)), hW64 _ 72 _ x (by decide) (c 72 72 rfl (by decide)),
        hW64 _ 64 _ x (by decide) (c 64 64 rfl (by decide)), hW64 _ 56 _ x (by decide) (c 56 56 rfl (by decide)),
        hW64 _ 48 _ x (by decide) (c 48 48 rfl (by decide)), hW64 _ 40 _ x (by decide) (c 40 40 rfl (by decide)),
        hW8 _ _ x (by omega), hW32 _ _ x (by omega),
        hW64 _ 24 _ x (by decide) (c 24 24 rfl (by decide)), hW64 _ 16 _ x (by decide) (c 16 16 rfl (by decide)),
        hW64 _ 8  _ x (by decide) (c 8  8  rfl (by decide)), hW64 _ 0  _ x (by decide) (c 0  0  rfl (by decide))]

/-- Sub-lemma 2a: data (10 B at `buf + 328`) + 4 `SolAccountMeta`s (64 B at `buf + 40`). -/
private theorem writeTransferCheckedDataMetas_spec
    (st : SvmState) (src mint dst auth : AccountView) (amount : UInt64) (dec : UInt8)
    (hSpLo : 344 ≤ st.stackSp.toNat) :
    let buf := st.stackSp - 344; let metas := buf + 40; let data := buf + 328
    ∃ sm3 : SvmState,
      (∀ {α : Type} (k : Ptr → SolanaM α) (r : α) (sEnd : SvmState), k buf sm3 = .ok r sEnd →
        (do let b ← stackAlloc 344; let m := b + 40; let d := b + 328
            storeU8 d 0 12; storeU64 d 1 amount; storeU8 d 9 dec
            CPI.writeMeta m src 1 0; CPI.writeMeta (m + 16) mint 0 0
            CPI.writeMeta (m + 32) dst 1 0; CPI.writeMeta (m + 48) auth 0 1; k b) st = .ok r sEnd) ∧
      sm3.cpiHandler = st.cpiHandler ∧ sm3.callerProgramId = st.callerProgramId ∧ sm3.txDataAllocated = st.txDataAllocated ∧
      sm3.mem data = 12 ∧ sm3.readU64 (data + 1) = amount ∧ sm3.mem (data + 9) = dec ∧
      sm3.readU64 metas = AccountView.keyPtr src ∧ sm3.mem (metas + 8) = 1 ∧ sm3.mem (metas + 9) = 0 ∧
      sm3.readU64 (metas + 16) = AccountView.keyPtr mint ∧ sm3.mem (metas + 16 + 8) = 0 ∧ sm3.mem (metas + 16 + 9) = 0 ∧
      sm3.readU64 (metas + 32) = AccountView.keyPtr dst ∧ sm3.mem (metas + 32 + 8) = 1 ∧ sm3.mem (metas + 32 + 9) = 0 ∧
      sm3.readU64 (metas + 48) = AccountView.keyPtr auth ∧ sm3.mem (metas + 48 + 8) = 0 ∧ sm3.mem (metas + 48 + 9) = 1 ∧
      (∀ x : UInt64, ¬ inSpanNat metas 64 x → ¬ inSpanNat data 10 x → sm3.mem x = st.mem x) := by
  intro buf metas data
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have hBufN : buf.toNat = st.stackSp.toNat - 344 := u64_sub_toNat_noWrap (by omega)
  have hSpLt := st.stackSp.toNat_lt
  have hOff : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 344 → (buf + c).toNat = buf.toNat + n :=
    fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hAdd : ∀ (a b : UInt64) (na nb : Nat), a.toNat = na → b.toNat = nb → na + nb ≤ 344 →
      (buf + a + b).toNat = buf.toNat + (na + nb) := fun a b na nb ha hb hab => by
    have h1 := hOff a na ha (by omega); rw [u64_add_toNat_noWrap (by omega), h1, hb]; omega
  have hMN   : metas.toNat = buf.toNat + 40 := hOff 40 40 rfl (by decide)
  have hM16N : (metas + 16).toNat = buf.toNat + 56 := hAdd 40 16 40 16 rfl rfl (by decide)
  have hM32N : (metas + 32).toNat = buf.toNat + 72 := hAdd 40 32 40 32 rfl rfl (by decide)
  have hM48N : (metas + 48).toNat = buf.toNat + 88 := hAdd 40 48 40 48 rfl rfl (by decide)
  have hDN   : data.toNat = buf.toNat + 328 := hOff 328 328 rfl (by decide)
  have hD1N  : (data + 1).toNat = buf.toNat + 329 := hAdd 328 1 328 1 rfl rfl (by decide)
  have hD9N  : (data + 9).toNat = buf.toNat + 337 := hAdd 328 9 328 9 rfl rfl (by decide)
  let sD0 : SvmState := { st with stackSp := buf }
  let sD1 := sD0.writeU8 (data + 0) 12; let sD2 := sD1.writeU64 (data + 1) amount; let sD3 := sD2.writeU8 (data + 9) dec
  have hDataF : ∀ x : UInt64, ¬ inSpanNat data 10 x → sD3.mem x = st.mem x := fun x hx =>
    (mem_writeU8_ne sD2 (data + 9) x dec (fun h => hx ⟨by rw [h, hD9N]; omega, by rw [h, hD9N]; omega⟩)).trans
    ((mem_writeU64_outside_span sD1 (data + 1) x amount (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)).trans
    (mem_writeU8_ne sD0 (data + 0) x 12 (fun h => by rw [u64_add_0] at h; exact hx ⟨by rw [h]; omega, by rw [h]; omega⟩)))
  obtain ⟨sm0, hwm0⟩ := writeMeta_total metas src 1 0 sD3
  obtain ⟨sm1, hwm1⟩ := writeMeta_total (metas + 16) mint 0 0 sm0
  obtain ⟨sm2, hwm2⟩ := writeMeta_total (metas + 32) dst 1 0 sm1
  obtain ⟨sm3, hwm3⟩ := writeMeta_total (metas + 48) auth 0 1 sm2
  obtain ⟨_, hM0Cpi, hM0Cid, hM0Al, hM0K, hM0W, hM0S, hM0F⟩ := writeMeta_ok_spec metas src 1 0 sD3 sm0 (by omega) hwm0
  obtain ⟨_, hM1Cpi, hM1Cid, hM1Al, hM1K, hM1W, hM1S, hM1F⟩ := writeMeta_ok_spec (metas + 16) mint 0 0 sm0 sm1 (by omega) hwm1
  obtain ⟨_, hM2Cpi, hM2Cid, hM2Al, hM2K, hM2W, hM2S, hM2F⟩ := writeMeta_ok_spec (metas + 32) dst 1 0 sm1 sm2 (by omega) hwm2
  obtain ⟨_, hM3Cpi, hM3Cid, hM3Al, hM3K, hM3W, hM3S, hM3F⟩ := writeMeta_ok_spec (metas + 48) auth 0 1 sm2 sm3 (by omega) hwm3
  have hSubM : ∀ (p x : UInt64), ¬ inSpanNat metas 64 x → metas.toNat ≤ p.toNat → p.toNat + 10 ≤ metas.toNat + 64 → ¬ inSpanNat p 10 x :=
    fun _ _ hx h1 h2 hin => hx (inSpanNat_sub_of_le h1 h2 hin)
  have hDataP : ∀ x, inSpanNat data 10 x → sm3.mem x = sD3.mem x := fun x hx =>
    (hM3F x (inSpanNat_disjoint_left (by omega) hx)).trans ((hM2F x (inSpanNat_disjoint_left (by omega) hx)).trans
    ((hM1F x (inSpanNat_disjoint_left (by omega) hx)).trans (hM0F x (inSpanNat_disjoint_left (by omega) hx))))
  have hKeepM : ∀ (p : Ptr) (a : AccountView) (w sg : UInt8) (sm : SvmState),
      p.toNat + 10 ≤ 2 ^ 64 → (∀ x, inSpanNat p 10 x → sm3.mem x = sm.mem x) →
      sm.readU64 p = AccountView.keyPtr a → sm.mem (p + 8) = w → sm.mem (p + 9) = sg →
      sm3.readU64 p = AccountView.keyPtr a ∧ sm3.mem (p + 8) = w ∧ sm3.mem (p + 9) = sg := fun p a w sg sm hp hEq hK hW hS => by
    have c8 : (8 : UInt64).toNat = 8 := rfl; have c9 : (9 : UInt64).toNat = 9 := rfl
    exact ⟨(readU64_eq_of_memEqRange (by omega) (fun x hx => hEq x ⟨hx.1, by have := hx.2; omega⟩)).trans hK,
      (hEq (p + 8) ⟨by rw [u64_add_toNat_noWrap (by omega), c8]; omega, by rw [u64_add_toNat_noWrap (by omega), c8]; omega⟩).trans hW,
      (hEq (p + 9) ⟨by rw [u64_add_toNat_noWrap (by omega), c9]; omega, by rw [u64_add_toNat_noWrap (by omega), c9]; omega⟩).trans hS⟩
  have hKM0 := hKeepM metas src 1 0 sm0 (by omega)
    (fun x hx => (hM3F x (inSpanNat_disjoint_right (by omega) hx)).trans ((hM2F x (inSpanNat_disjoint_right (by omega) hx)).trans
      (hM1F x (inSpanNat_disjoint_right (by omega) hx)))) hM0K hM0W hM0S
  have hKM1 := hKeepM (metas + 16) mint 0 0 sm1 (by omega)
    (fun x hx => (hM3F x (inSpanNat_disjoint_right (by omega) hx)).trans (hM2F x (inSpanNat_disjoint_right (by omega) hx))) hM1K hM1W hM1S
  have hKM2 := hKeepM (metas + 32) dst 1 0 sm2 (by omega)
    (fun x hx => hM3F x (inSpanNat_disjoint_right (by omega) hx)) hM2K hM2W hM2S
  refine ⟨sm3, fun k r sEnd hk => step_ok ((stackAlloc_ok_iff 344 buf st sD0).mpr ⟨rfl, rfl⟩)
      (step_st8 (step_st64 (step_st8 (step_ok hwm0 (step_ok hwm1 (step_ok hwm2 (step_ok hwm3 hk))))))),
    by rw [hM3Cpi, hM2Cpi, hM1Cpi, hM0Cpi]; rfl, by rw [hM3Cid, hM2Cid, hM1Cid, hM0Cid]; rfl,
    by rw [hM3Al, hM2Al, hM1Al, hM0Al]; rfl, ?_, ?_, ?_,
    hKM0.1, hKM0.2.1, hKM0.2.2, hKM1.1, hKM1.2.1, hKM1.2.2, hKM2.1, hKM2.2.1, hKM2.2.2, hM3K, hM3W, hM3S,
    fun x hnm hnd => (hM3F x (hSubM _ x hnm (by omega) (by omega))).trans ((hM2F x (hSubM _ x hnm (by omega) (by omega))).trans
      ((hM1F x (hSubM _ x hnm (by omega) (by omega))).trans ((hM0F x (hSubM _ x hnm (by omega) (by omega))).trans (hDataF x hnd))))⟩
  · rw [hDataP data ⟨Nat.le_refl _, by omega⟩]
    exact (mem_writeU8_ne sD2 (data + 9) data dec (fun h => by have := congrArg UInt64.toNat h; omega)).trans
      ((mem_writeU64_outside_span sD1 (data + 1) data amount (by omega) (fun hin => by have := hin.1; omega)).trans
      (by dsimp only [sD1]; rw [u64_add_0]; exact mem_writeU8_same sD0 data 12))
  · exact (readU64_eq_of_memEqRange (s1 := sm3) (s2 := sD3) (a := data + 1) (by omega)
        (fun x hx => hDataP x ⟨by have := hx.1; omega, by have := hx.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)).trans
      ((readU64_eq_of_memEqRange (s1 := sD3) (s2 := sD2) (a := data + 1) (by omega)
        (fun x hx => mem_writeU8_ne sD2 (data + 9) x dec (fun h => by subst h; have := hx.2; have : (8 : UInt64).toNat = 8 := rfl; omega))).trans
        (SvmState.readU64_writeU64_same sD1 (data + 1) amount))
  · rw [hDataP (data + 9) ⟨by omega, by omega⟩]; exact mem_writeU8_same sD2 (data + 9) dec

/-- Sub-lemma 2b: 4 `SolAccountInfo`s (224 B at `buf + 104`) + `SolInstruction` (40 B at `buf`). -/
private theorem writeTransferCheckedInfosIx_spec
    (sm3 : SvmState) (buf : Ptr) (tokProg src mint dst auth : AccountView)
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hSrcHi : STACK_MEM_HI.toNat ≤ src.toNat) (hSrcNW : src.toNat + 88 < 2 ^ 64)
    (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hDstHi : STACK_MEM_HI.toNat ≤ dst.toNat) (hDstNW : dst.toNat + 88 < 2 ^ 64)
    (hAuthHi : STACK_MEM_HI.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64) :
    let metas := buf + 40; let infos := buf + 104; let data := buf + 328
    ∃ sPre : SvmState,
      (∀ {α : Type} (k : Unit → SolanaM α) (r : α) (sEnd : SvmState), k () sPre = .ok r sEnd →
        (do CPI.writeAccountInfo infos src; CPI.writeAccountInfo (infos + 56) mint
            CPI.writeAccountInfo (infos + 112) dst; CPI.writeAccountInfo (infos + 168) auth
            CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10; k ()) sm3 = .ok r sEnd) ∧
      sPre.cpiHandler = sm3.cpiHandler ∧ sPre.callerProgramId = sm3.callerProgramId ∧ sPre.txDataAllocated = sm3.txDataAllocated ∧
      memReadU64 sPre.mem buf = AccountView.keyPtr tokProg ∧ memReadU64 sPre.mem (buf + 8) = metas ∧
      memReadU64 sPre.mem (buf + 16) = 4 ∧ memReadU64 sPre.mem (buf + 24) = data ∧ memReadU64 sPre.mem (buf + 32) = 10 ∧
      decodeCpiInfos sPre.mem infos 4 =
        [ { infoPtr := infos,       keyPtr := AccountView.keyPtr src,  lamportsPtr := src  + ABI.accLamportsOffset,
            dataLen := sm3.readU64 (src  + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src,  ownerPtr := AccountView.ownerPtr src,
            isSigner := sm3.mem (src  + ABI.accIsSignerOffset) != 0, isWritable := sm3.mem (src  + ABI.accIsWritableOffset) != 0 },
          { infoPtr := infos + 56,  keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
            dataLen := sm3.readU64 (mint + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr mint, ownerPtr := AccountView.ownerPtr mint,
            isSigner := sm3.mem (mint + ABI.accIsSignerOffset) != 0, isWritable := sm3.mem (mint + ABI.accIsWritableOffset) != 0 },
          { infoPtr := infos + 112, keyPtr := AccountView.keyPtr dst,  lamportsPtr := dst  + ABI.accLamportsOffset,
            dataLen := sm3.readU64 (dst  + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst,  ownerPtr := AccountView.ownerPtr dst,
            isSigner := sm3.mem (dst  + ABI.accIsSignerOffset) != 0, isWritable := sm3.mem (dst  + ABI.accIsWritableOffset) != 0 },
          { infoPtr := infos + 168, keyPtr := AccountView.keyPtr auth, lamportsPtr := auth + ABI.accLamportsOffset,
            dataLen := sm3.readU64 (auth + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr auth, ownerPtr := AccountView.ownerPtr auth,
            isSigner := sm3.mem (auth + ABI.accIsSignerOffset) != 0, isWritable := sm3.mem (auth + ABI.accIsWritableOffset) != 0 } ] ∧
      memReadU64 sPre.mem (infos + 16) = sm3.readU64 (src + ABI.accDataLenOffset) ∧
      memReadU64 sPre.mem (infos + 56 + 16) = sm3.readU64 (mint + ABI.accDataLenOffset) ∧
      memReadU64 sPre.mem (infos + 112 + 16) = sm3.readU64 (dst + ABI.accDataLenOffset) ∧
      memReadU64 sPre.mem (infos + 168 + 16) = sm3.readU64 (auth + ABI.accDataLenOffset) ∧
      (∀ x : UInt64, ¬ inSpanNat buf 40 x → ¬ inSpanNat infos 224 x → sPre.mem x = sm3.mem x) := by
  intro metas infos data
  have hStackLt := STACK_MEM_HI.toNat_lt
  have hOff : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 344 → (buf + c).toNat = buf.toNat + n :=
    fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hAdd : ∀ (a b : UInt64) (na nb : Nat), a.toNat = na → b.toNat = nb → na + nb ≤ 344 →
      (buf + a + b).toNat = buf.toNat + (na + nb) := fun a b na nb ha hb hab => by
    have h1 := hOff a na ha (by omega); rw [u64_add_toNat_noWrap (by omega), h1, hb]; omega
  have hIN    : infos.toNat = buf.toNat + 104 := hOff 104 104 rfl (by decide)
  have hI56N  : (infos + 56).toNat = buf.toNat + 160 := hAdd 104 56 104 56 rfl rfl (by decide)
  have hI112N : (infos + 112).toNat = buf.toNat + 216 := hAdd 104 112 104 112 rfl rfl (by decide)
  have hI168N : (infos + 168).toNat = buf.toNat + 272 := hAdd 104 168 104 168 rfl rfl (by decide)
  obtain ⟨si0, hwi0⟩ := writeAccountInfo_total infos src sm3
  obtain ⟨si1, hwi1⟩ := writeAccountInfo_total (infos + 56) mint si0
  obtain ⟨si2, hwi2⟩ := writeAccountInfo_total (infos + 112) dst si1
  obtain ⟨si3, hwi3⟩ := writeAccountInfo_total (infos + 168) auth si2
  obtain ⟨sPre, hwIx⟩ := writeInstruction_total buf (AccountView.keyPtr tokProg) metas 4 data 10 si3
  obtain ⟨_, hI0Cpi, hI0Cid, hI0Al, hI0K, hI0L, hI0DL, hI0D, hI0O, hI0Sg, hI0Wr, hI0F⟩ := writeAccountInfo_ok_spec infos src sm3 si0 (by omega) hwi0
  obtain ⟨_, hI1Cpi, hI1Cid, hI1Al, hI1K, hI1L, hI1DL, hI1D, hI1O, hI1Sg, hI1Wr, hI1F⟩ := writeAccountInfo_ok_spec (infos + 56) mint si0 si1 (by omega) hwi1
  obtain ⟨_, hI2Cpi, hI2Cid, hI2Al, hI2K, hI2L, hI2DL, hI2D, hI2O, hI2Sg, hI2Wr, hI2F⟩ := writeAccountInfo_ok_spec (infos + 112) dst si1 si2 (by omega) hwi2
  obtain ⟨_, hI3Cpi, hI3Cid, hI3Al, hI3K, hI3L, hI3DL, hI3D, hI3O, hI3Sg, hI3Wr, hI3F⟩ := writeAccountInfo_ok_spec (infos + 168) auth si2 si3 (by omega) hwi3
  obtain ⟨_, hIxCpi, hIxCid, hIxAl, hIxPk, hIxMp, hIxNm, hIxDp, hIxDl, hIxF⟩ := writeInstruction_ok_spec buf (AccountView.keyPtr tokProg) metas 4 data 10 si3 sPre (by omega) hwIx
  have hSubI : ∀ (p x : UInt64), ¬ inSpanNat infos 224 x → infos.toNat ≤ p.toNat → p.toNat + 51 ≤ infos.toNat + 224 → ¬ inSpanNat p 51 x :=
    fun _ _ hx h1 h2 hin => hx (inSpanNat_sub_of_le h1 h2 hin)
  have hSi0Acc : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → si0.mem x = sm3.mem x := fun x hx => hI0F x (fun hin => by have := hin.2; omega)
  have hSi1Acc : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → si1.mem x = sm3.mem x := fun x hx => (hI1F x (fun hin => by have := hin.2; omega)).trans (hSi0Acc x hx)
  have hSi2Acc : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → si2.mem x = sm3.mem x := fun x hx => (hI2F x (fun hin => by have := hin.2; omega)).trans (hSi1Acc x hx)
  have hAccEq : ∀ (st' : SvmState) (a : AccountView), (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st'.mem x = sm3.mem x) →
      STACK_MEM_HI.toNat ≤ a.toNat → a.toNat + 88 < 2 ^ 64 →
      st'.readU64 (a + ABI.accDataLenOffset) = sm3.readU64 (a + ABI.accDataLenOffset) ∧
      st'.mem (a + ABI.accIsSignerOffset) = sm3.mem (a + ABI.accIsSignerOffset) ∧
      st'.mem (a + ABI.accIsWritableOffset) = sm3.mem (a + ABI.accIsWritableOffset) := fun _ a hEq haHi haNW => by
    have c80 : ABI.accDataLenOffset.toNat = 80 := rfl; have c1 : ABI.accIsSignerOffset.toNat = 1 := rfl; have c2 : ABI.accIsWritableOffset.toNat = 2 := rfl
    exact ⟨readU64_of_eqHi hEq (by rw [u64_add_toNat_noWrap (by omega), c80]; omega) (by rw [u64_add_toNat_noWrap (by omega), c80]; omega),
      hEq _ (by rw [u64_add_toNat_noWrap (by omega), c1]; omega), hEq _ (by rw [u64_add_toNat_noWrap (by omega), c2]; omega)⟩
  have hMintA := hAccEq si0 mint hSi0Acc hMintHi hMintNW
  have hDstA  := hAccEq si1 dst  hSi1Acc hDstHi  hDstNW
  have hAuthA := hAccEq si2 auth hSi2Acc hAuthHi hAuthNW
  have hDecI : ∀ (p : Ptr) (a : AccountView) (stPrev si : SvmState), p.toNat + 51 ≤ 2 ^ 64 →
      (∀ x, inSpanNat p 51 x → sPre.mem x = si.mem x) →
      si.readU64 p = AccountView.keyPtr a → si.readU64 (p + 8) = a + ABI.accLamportsOffset →
      si.readU64 (p + 16) = stPrev.readU64 (a + ABI.accDataLenOffset) →
      si.readU64 (p + 24) = AccountView.dataPtr a → si.readU64 (p + 32) = AccountView.ownerPtr a →
      si.mem (p + 48) = stPrev.mem (a + ABI.accIsSignerOffset) → si.mem (p + 49) = stPrev.mem (a + ABI.accIsWritableOffset) →
      memReadU64 sPre.mem p = AccountView.keyPtr a ∧ memReadU64 sPre.mem (p + 8) = a + ABI.accLamportsOffset ∧
      memReadU64 sPre.mem (p + 16) = stPrev.readU64 (a + ABI.accDataLenOffset) ∧
      memReadU64 sPre.mem (p + 24) = AccountView.dataPtr a ∧ memReadU64 sPre.mem (p + 32) = AccountView.ownerPtr a ∧
      sPre.mem (p + 48) = stPrev.mem (a + ABI.accIsSignerOffset) ∧ sPre.mem (p + 49) = stPrev.mem (a + ABI.accIsWritableOffset) := by
    intro p a stPrev si hp hEq h0 h8 h16 h24 h32 h48 h49
    have c48 : (48 : UInt64).toNat = 48 := rfl; have c49 : (49 : UInt64).toNat = 49 := rfl
    have hR : ∀ c : UInt64, c.toNat + 8 ≤ 51 → memReadU64 sPre.mem (p + c) = si.readU64 (p + c) := fun c hc => by
      rw [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        (fun x hx => hEq x ⟨by have := hx.1; rw [u64_add_toNat_noWrap (by omega)] at this; omega,
          by have := hx.2; rw [u64_add_toNat_noWrap (by omega)] at this; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
    exact ⟨by simpa [u64_add_0] using (hR 0 (by decide)).trans (by rw [u64_add_0]; exact h0),
      (hR 8 (by decide)).trans h8, (hR 16 (by decide)).trans h16, (hR 24 (by decide)).trans h24, (hR 32 (by decide)).trans h32,
      (hEq (p + 48) ⟨by rw [u64_add_toNat_noWrap (by omega), c48]; omega, by rw [u64_add_toNat_noWrap (by omega), c48]; omega⟩).trans h48,
      (hEq (p + 49) ⟨by rw [u64_add_toNat_noWrap (by omega), c49]; omega, by rw [u64_add_toNat_noWrap (by omega), c49]; omega⟩).trans h49⟩
  have hDI0 := hDecI infos src sm3 si0 (by omega)
    (fun x hx => (hIxF x (inSpanNat_disjoint_left (by omega) hx)).trans ((hI3F x (inSpanNat_disjoint_right (by omega) hx)).trans
      ((hI2F x (inSpanNat_disjoint_right (by omega) hx)).trans (hI1F x (inSpanNat_disjoint_right (by omega) hx))))) hI0K hI0L hI0DL hI0D hI0O hI0Sg hI0Wr
  have hDI1 := hDecI (infos + 56) mint si0 si1 (by omega)
    (fun x hx => (hIxF x (inSpanNat_disjoint_left (by omega) hx)).trans ((hI3F x (inSpanNat_disjoint_right (by omega) hx)).trans
      (hI2F x (inSpanNat_disjoint_right (by omega) hx)))) hI1K hI1L hI1DL hI1D hI1O hI1Sg hI1Wr
  have hDI2 := hDecI (infos + 112) dst si1 si2 (by omega)
    (fun x hx => (hIxF x (inSpanNat_disjoint_left (by omega) hx)).trans (hI3F x (inSpanNat_disjoint_right (by omega) hx))) hI2K hI2L hI2DL hI2D hI2O hI2Sg hI2Wr
  have hDI3 := hDecI (infos + 168) auth si2 si3 (by omega)
    (fun x hx => hIxF x (inSpanNat_disjoint_left (by omega) hx)) hI3K hI3L hI3DL hI3D hI3O hI3Sg hI3Wr
  have c56 : (56 : UInt64).toNat = 56 := rfl; have c112 : (112 : UInt64).toNat = 112 := rfl
  refine ⟨sPre, fun k r sEnd hk => step_ok hwi0 (step_ok hwi1 (step_ok hwi2 (step_ok hwi3 (step_ok hwIx hk)))),
    by rw [hIxCpi, hI3Cpi, hI2Cpi, hI1Cpi, hI0Cpi], by rw [hIxCid, hI3Cid, hI2Cid, hI1Cid, hI0Cid],
    by rw [hIxAl, hI3Al, hI2Al, hI1Al, hI0Al],
    by rw [memReadU64_eq_readU64]; exact hIxPk, by rw [memReadU64_eq_readU64]; exact hIxMp,
    by rw [memReadU64_eq_readU64]; exact hIxNm, by rw [memReadU64_eq_readU64]; exact hIxDp,
    by rw [memReadU64_eq_readU64]; exact hIxDl, ?_,
    hDI0.2.2.1, hDI1.2.2.1.trans hMintA.1, hDI2.2.2.1.trans hDstA.1, hDI3.2.2.1.trans hAuthA.1,
    fun x hnb hni => (hIxF x hnb).trans ((hI3F x (hSubI _ x hni (by omega) (by omega))).trans
      ((hI2F x (hSubI _ x hni (by omega) (by omega))).trans ((hI1F x (hSubI _ x hni (by omega) (by omega))).trans
      (hI0F x (hSubI _ x hni (by omega) (by omega))))))⟩
  unfold decodeCpiInfos decodeCpiInfos decodeCpiInfos decodeCpiInfos decodeCpiInfos
  rw [show infos + 56 + 56 = infos + 112 from by rw [u64_add_assoc]; rfl,
      show infos + 112 + 56 = infos + 168 from by rw [u64_add_assoc]; rfl,
      hDI0.1, hDI0.2.1, hDI0.2.2.1, hDI0.2.2.2.1, hDI0.2.2.2.2.1, hDI0.2.2.2.2.2.1, hDI0.2.2.2.2.2.2,
      hDI1.1, hDI1.2.1, hDI1.2.2.1, hDI1.2.2.2.1, hDI1.2.2.2.2.1, hDI1.2.2.2.2.2.1, hDI1.2.2.2.2.2.2,
      hDI2.1, hDI2.2.1, hDI2.2.2.1, hDI2.2.2.2.1, hDI2.2.2.2.2.1, hDI2.2.2.2.2.2.1, hDI2.2.2.2.2.2.2,
      hDI3.1, hDI3.2.1, hDI3.2.2.1, hDI3.2.2.2.1, hDI3.2.2.2.2.1, hDI3.2.2.2.2.2.1, hDI3.2.2.2.2.2.2,
      hMintA.1, hMintA.2.1, hMintA.2.2, hDstA.1, hDstA.2.1, hDstA.2.2, hAuthA.1, hAuthA.2.1, hAuthA.2.2]

/-- Modular spec for the 344-byte `TransferChecked` CPI stack frame inside `CPI.cpiExecTransferChecked`. -/
private theorem writeTransferCheckedBuf_spec
    (st : SvmState) (tokProg src mint dst auth : AccountView) (amount : UInt64) (dec : UInt8)
    (hSpLo : 344 ≤ st.stackSp.toNat) (hSpHi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSrcHi : STACK_MEM_HI.toNat ≤ src.toNat) (hSrcNW : src.toNat + 88 < 2 ^ 64)
    (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hDstHi : STACK_MEM_HI.toNat ≤ dst.toNat) (hDstNW : dst.toNat + 88 < 2 ^ 64)
    (hAuthHi : STACK_MEM_HI.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64) :
    let buf := st.stackSp - 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
    ∃ sPre : SvmState,
      (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (sEnd : SvmState), k buf infos sPre = .ok r sEnd →
        (do let b ← stackAlloc 344; let m := b + 40; let inf := b + 104; let d := b + 328
            storeU8 d 0 12; storeU64 d 1 amount; storeU8 d 9 dec
            CPI.writeMeta m src 1 0; CPI.writeMeta (m + 16) mint 0 0
            CPI.writeMeta (m + 32) dst 1 0; CPI.writeMeta (m + 48) auth 0 1
            CPI.writeAccountInfo inf src; CPI.writeAccountInfo (inf + 56) mint
            CPI.writeAccountInfo (inf + 112) dst; CPI.writeAccountInfo (inf + 168) auth
            CPI.writeInstruction b (AccountView.keyPtr tokProg) m 4 d 10; k b inf) st = .ok r sEnd) ∧
      sPre.cpiHandler = st.cpiHandler ∧ sPre.callerProgramId = st.callerProgramId ∧ sPre.txDataAllocated = st.txDataAllocated ∧
      memReadU64 sPre.mem buf = AccountView.keyPtr tokProg ∧ memReadU64 sPre.mem (buf + 8) = metas ∧
      memReadU64 sPre.mem (buf + 16) = 4 ∧ memReadU64 sPre.mem (buf + 24) = data ∧ memReadU64 sPre.mem (buf + 32) = 10 ∧
      sPre.mem data = 12 ∧ memReadU64 sPre.mem (data + 1) = amount ∧ sPre.mem (data + 9) = dec ∧
      decodeCpiMetas sPre.mem metas 4 =
        [ { pubkeyPtr := AccountView.keyPtr src,  isWritable := true,  isSigner := false },
          { pubkeyPtr := AccountView.keyPtr mint, isWritable := false, isSigner := false },
          { pubkeyPtr := AccountView.keyPtr dst,  isWritable := true,  isSigner := false },
          { pubkeyPtr := AccountView.keyPtr auth, isWritable := false, isSigner := true  } ] ∧
      decodeCpiInfos sPre.mem infos 4 =
        [ { infoPtr := infos,       keyPtr := AccountView.keyPtr src,  lamportsPtr := src  + ABI.accLamportsOffset,
            dataLen := st.readU64 (src  + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src,  ownerPtr := AccountView.ownerPtr src,
            isSigner := st.mem (src  + ABI.accIsSignerOffset) != 0, isWritable := st.mem (src  + ABI.accIsWritableOffset) != 0 },
          { infoPtr := infos + 56,  keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
            dataLen := st.readU64 (mint + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr mint, ownerPtr := AccountView.ownerPtr mint,
            isSigner := st.mem (mint + ABI.accIsSignerOffset) != 0, isWritable := st.mem (mint + ABI.accIsWritableOffset) != 0 },
          { infoPtr := infos + 112, keyPtr := AccountView.keyPtr dst,  lamportsPtr := dst  + ABI.accLamportsOffset,
            dataLen := st.readU64 (dst  + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst,  ownerPtr := AccountView.ownerPtr dst,
            isSigner := st.mem (dst  + ABI.accIsSignerOffset) != 0, isWritable := st.mem (dst  + ABI.accIsWritableOffset) != 0 },
          { infoPtr := infos + 168, keyPtr := AccountView.keyPtr auth, lamportsPtr := auth + ABI.accLamportsOffset,
            dataLen := st.readU64 (auth + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr auth, ownerPtr := AccountView.ownerPtr auth,
            isSigner := st.mem (auth + ABI.accIsSignerOffset) != 0, isWritable := st.mem (auth + ABI.accIsWritableOffset) != 0 } ] ∧
      memReadU64 sPre.mem (infos + 16) = st.readU64 (src + ABI.accDataLenOffset) ∧
      memReadU64 sPre.mem (infos + 56 + 16) = st.readU64 (mint + ABI.accDataLenOffset) ∧
      memReadU64 sPre.mem (infos + 112 + 16) = st.readU64 (dst + ABI.accDataLenOffset) ∧
      memReadU64 sPre.mem (infos + 168 + 16) = st.readU64 (auth + ABI.accDataLenOffset) ∧
      (∀ x : UInt64, ¬ inSpanNat buf 344 x → sPre.mem x = st.mem x) := by
  intro buf metas infos data
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have hBufN : buf.toNat = st.stackSp.toNat - 344 := u64_sub_toNat_noWrap (by omega)
  have hSpLt := st.stackSp.toNat_lt
  have hOff : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 344 → (buf + c).toNat = buf.toNat + n :=
    fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hAdd : ∀ (a b : UInt64) (na nb : Nat), a.toNat = na → b.toNat = nb → na + nb ≤ 344 →
      (buf + a + b).toNat = buf.toNat + (na + nb) := fun a b na nb ha hb hab => by
    have h1 := hOff a na ha (by omega); rw [u64_add_toNat_noWrap (by omega), h1, hb]; omega
  have hMN   : metas.toNat = buf.toNat + 40 := hOff 40 40 rfl (by decide)
  have hM16N : (metas + 16).toNat = buf.toNat + 56 := hAdd 40 16 40 16 rfl rfl (by decide)
  have hM32N : (metas + 32).toNat = buf.toNat + 72 := hAdd 40 32 40 32 rfl rfl (by decide)
  have hM48N : (metas + 48).toNat = buf.toNat + 88 := hAdd 40 48 40 48 rfl rfl (by decide)
  have hIN   : infos.toNat = buf.toNat + 104 := hOff 104 104 rfl (by decide)
  have hDN   : data.toNat = buf.toNat + 328 := hOff 328 328 rfl (by decide)
  have hD1N  : (data + 1).toNat = buf.toNat + 329 := hAdd 328 1 328 1 rfl rfl (by decide)
  have hD9N  : (data + 9).toNat = buf.toNat + 337 := hAdd 328 9 328 9 rfl rfl (by decide)
  obtain ⟨sm3, hPart1, h1Cpi, h1Cid, h1Al, hD0, hD1, hD9,
    hM0K, hM0W, hM0S, hM1K, hM1W, hM1S, hM2K, hM2W, hM2S, hM3K, hM3W, hM3S, h1F⟩ :=
    writeTransferCheckedDataMetas_spec st src mint dst auth amount dec hSpLo
  obtain ⟨sPre, hPart2, h2Cpi, h2Cid, h2Al, hPk, hMp, hNm, hDp, hDl, hInfos, hL0, hL1, hL2, hL3, h2F⟩ :=
    writeTransferCheckedInfosIx_spec sm3 buf tokProg src mint dst auth (by omega)
      hSrcHi hSrcNW hMintHi hMintNW hDstHi hDstNW hAuthHi hAuthNW
  change ∀ x : UInt64, ¬ inSpanNat metas 64 x → ¬ inSpanNat data 10 x → sm3.mem x = st.mem x at h1F
  change ∀ x : UInt64, ¬ inSpanNat buf 40 x → ¬ inSpanNat infos 224 x → sPre.mem x = sm3.mem x at h2F
  have hEqHi : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sm3.mem x = st.mem x := fun x hx =>
    h1F x (fun hin => by have := hin.2; omega) (fun hin => by have := hin.2; omega)
  have hAccSm3 : ∀ (a : AccountView), STACK_MEM_HI.toNat ≤ a.toNat → a.toNat + 88 < 2 ^ 64 →
      sm3.readU64 (a + ABI.accDataLenOffset) = st.readU64 (a + ABI.accDataLenOffset) ∧
      sm3.mem (a + ABI.accIsSignerOffset) = st.mem (a + ABI.accIsSignerOffset) ∧
      sm3.mem (a + ABI.accIsWritableOffset) = st.mem (a + ABI.accIsWritableOffset) := fun a haHi haNW => by
    have c80 : ABI.accDataLenOffset.toNat = 80 := rfl; have c1 : ABI.accIsSignerOffset.toNat = 1 := rfl; have c2 : ABI.accIsWritableOffset.toNat = 2 := rfl
    exact ⟨readU64_of_eqHi hEqHi (by rw [u64_add_toNat_noWrap (by omega), c80]; omega) (by rw [u64_add_toNat_noWrap (by omega), c80]; omega),
      hEqHi _ (by rw [u64_add_toNat_noWrap (by omega), c1]; omega), hEqHi _ (by rw [u64_add_toNat_noWrap (by omega), c2]; omega)⟩
  have hSrcA := hAccSm3 src hSrcHi hSrcNW; have hMintA := hAccSm3 mint hMintHi hMintNW
  have hDstA := hAccSm3 dst hDstHi hDstNW; have hAuthA := hAccSm3 auth hAuthHi hAuthNW
  have hMetasKeep : ∀ x, inSpanNat metas 64 x → sPre.mem x = sm3.mem x := fun x hx =>
    h2F x (inSpanNat_disjoint_left (by omega) hx) (inSpanNat_disjoint_right (by omega) hx)
  have hDataKeep : ∀ x, inSpanNat data 10 x → sPre.mem x = sm3.mem x := fun x hx =>
    h2F x (inSpanNat_disjoint_left (by omega) hx) (inSpanNat_disjoint_left (by omega) hx)
  have hMetaAt : ∀ (p : Ptr) (a : AccountView) (w sg : UInt8), metas.toNat ≤ p.toNat → p.toNat + 10 ≤ metas.toNat + 64 →
      sm3.readU64 p = AccountView.keyPtr a → sm3.mem (p + 8) = w → sm3.mem (p + 9) = sg →
      memReadU64 sPre.mem p = AccountView.keyPtr a ∧ sPre.mem (p + 8) = w ∧ sPre.mem (p + 9) = sg := fun p a w sg h1 h2 hK hW hS => by
    have c8 : (8 : UInt64).toNat = 8 := rfl; have c9 : (9 : UInt64).toNat = 9 := rfl
    have hp8 : (p + 8).toNat = p.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), c8]
    have hp9 : (p + 9).toNat = p.toNat + 9 := by rw [u64_add_toNat_noWrap (by omega), c9]
    exact ⟨by rw [memReadU64_eq_readU64, ← hK]; exact readU64_eq_of_memEqRange (by omega) (fun x hx => hMetasKeep x ⟨by have := hx.1; omega, by have := hx.2; omega⟩),
      (hMetasKeep (p + 8) ⟨by omega, by omega⟩).trans hW, (hMetasKeep (p + 9) ⟨by omega, by omega⟩).trans hS⟩
  have hDM0 := hMetaAt metas src 1 0 (Nat.le_refl _) (by omega) hM0K hM0W hM0S
  have hDM1 := hMetaAt (metas + 16) mint 0 0 (by omega) (by omega) hM1K hM1W hM1S
  have hDM2 := hMetaAt (metas + 32) dst 1 0 (by omega) (by omega) hM2K hM2W hM2S
  have hDM3 := hMetaAt (metas + 48) auth 0 1 (by omega) (by omega) hM3K hM3W hM3S
  have c16 : (16 : UInt64).toNat = 16 := rfl; have c32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨sPre, fun k r sEnd hk => hPart1 (fun b => do
      let inf := b + 104
      CPI.writeAccountInfo inf src; CPI.writeAccountInfo (inf + 56) mint
      CPI.writeAccountInfo (inf + 112) dst; CPI.writeAccountInfo (inf + 168) auth
      CPI.writeInstruction b (AccountView.keyPtr tokProg) (b + 40) 4 (b + 328) 10; k b inf) r sEnd (hPart2 (fun _ => k buf infos) r sEnd hk),
    h2Cpi.trans h1Cpi, h2Cid.trans h1Cid, h2Al.trans h1Al, hPk, hMp, hNm, hDp, hDl,
    (hDataKeep data ⟨Nat.le_refl _, by omega⟩).trans hD0,
    by rw [memReadU64_eq_readU64, ← hD1]; exact readU64_eq_of_memEqRange (by omega)
        (fun x hx => hDataKeep x ⟨by have := hx.1; omega, by have := hx.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩),
    (hDataKeep (data + 9) ⟨by omega, by omega⟩).trans hD9, ?_, ?_,
    hL0.trans hSrcA.1, hL1.trans hMintA.1, hL2.trans hDstA.1, hL3.trans hAuthA.1,
    fun x hx => (h2F x (fun hin => hx (inSpanNat_sub_of_le (Nat.le_refl _) (by omega) hin))
        (fun hin => hx (inSpanNat_sub_of_le (by omega) (by omega) hin))).trans
      (h1F x (fun hin => hx (inSpanNat_sub_of_le (by omega) (by omega) hin))
        (fun hin => hx (inSpanNat_sub_of_le (by omega) (by omega) hin)))⟩
  · unfold decodeCpiMetas decodeCpiMetas decodeCpiMetas decodeCpiMetas decodeCpiMetas
    rw [show metas + 16 + 16 = metas + 32 from by rw [u64_add_assoc]; rfl,
        show metas + 32 + 16 = metas + 48 from by rw [u64_add_assoc]; rfl,
        hDM0.1, hDM0.2.1, hDM0.2.2, hDM1.1, hDM1.2.1, hDM1.2.2, hDM2.1, hDM2.2.1, hDM2.2.2, hDM3.1, hDM3.2.1, hDM3.2.2]; rfl
  · rw [hInfos, hSrcA.1, hSrcA.2.1, hSrcA.2.2, hMintA.1, hMintA.2.1, hMintA.2.2,
        hDstA.1, hDstA.2.1, hDstA.2.2, hAuthA.1, hAuthA.2.1, hAuthA.2.2]

/-- Prove `cpiSignedBySeeds` for a 3-seed PDA buffer written by `writePda3Sbuf_spec`. -/
private theorem pda3_signedBySeeds_ok
    (s stSbuf sPre : SvmState) (dex vaultPda : AccountView) (tagU32 : UInt32) (bump : UInt8) (sbuf : Ptr)
    (hCallerL : s.callerProgramId.length = 32) (hCidPre : sPre.callerProgramId = s.callerProgramId)
    (hSbufLo : 64 ≤ sbuf.toNat) (hSbufHi : sbuf.toNat + 104 ≤ STACK_MEM_HI.toNat)
    (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 < 2 ^ 64)
    (hVaultHi : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 < 2 ^ 64)
    (hPreSbuf : ∀ x : UInt64, inSpanNat sbuf 104 x → sPre.mem x = stSbuf.mem x)
    (hPreAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s.mem x)
    (hSbufTag : stSbuf.readU32 (sbuf + 32) = tagU32) (hSbufBump : stSbuf.mem (sbuf + 32 + 4) = bump)
    (hSbufSeed0 : stSbuf.readU64 (sbuf + 40 + 0) = sbuf + 32) (hSbufSeed1 : stSbuf.readU64 (sbuf + 40 + 8) = 4)
    (hSbufSeed2 : stSbuf.readU64 (sbuf + 40 + 16) = AccountView.keyPtr dex) (hSbufSeed3 : stSbuf.readU64 (sbuf + 40 + 24) = 32)
    (hSbufSeed4 : stSbuf.readU64 (sbuf + 40 + 32) = sbuf + 32 + 4) (hSbufSeed5 : stSbuf.readU64 (sbuf + 40 + 40) = 1)
    (hSbufSig0 : stSbuf.readU64 (sbuf + 88 + 0) = sbuf + 40) (hSbufSig1 : stSbuf.readU64 (sbuf + 88 + 8) = 3)
    (hPda : pdaDerive (pda3SeedsBytes tagU32 (accKey s dex) bump) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    cpiSignedBySeeds sPre.mem sPre.callerProgramId (AccountView.keyPtr vaultPda) (sbuf + 88) 1 = true := by
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hOff : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 104 → (sbuf + c).toNat = sbuf.toNat + n :=
    fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hAdd : ∀ (a b : UInt64) (na nb : Nat), a.toNat = na → b.toNat = nb → na + nb ≤ 104 →
      (sbuf + a + b).toNat = sbuf.toNat + (na + nb) := fun a b na nb ha hb hab => by
    have h1 := hOff a na ha (by omega); rw [u64_add_toNat_noWrap (by omega), h1, hb]; omega
  let seedBuf := sbuf + 32; let seedsArr := sbuf + 40; let signersArr := sbuf + 88
  have hSeedN  : seedBuf.toNat = sbuf.toNat + 32 := hOff 32 32 rfl (by decide)
  have hSeed4N : (seedBuf + 4).toNat = sbuf.toNat + 36 := hAdd 32 4 32 4 rfl rfl (by decide)
  have hSeedsN : seedsArr.toNat = sbuf.toNat + 40 := hOff 40 40 rfl (by decide)
  have hSigN   : signersArr.toNat = sbuf.toNat + 88 := hOff 88 88 rfl (by decide)
  have hSig8N  : (signersArr + 8).toNat = sbuf.toNat + 96 := hAdd 88 8 88 8 rfl rfl (by decide)
  have hSa8N   : (seedsArr + 8).toNat = sbuf.toNat + 48 := hAdd 40 8 40 8 rfl rfl (by decide)
  have hSa16N  : (seedsArr + 16).toNat = sbuf.toNat + 56 := hAdd 40 16 40 16 rfl rfl (by decide)
  have hSa24N  : (seedsArr + 24).toNat = sbuf.toNat + 64 := hAdd 40 24 40 24 rfl rfl (by decide)
  have hSa32N  : (seedsArr + 32).toNat = sbuf.toNat + 72 := hAdd 40 32 40 32 rfl rfl (by decide)
  have hSa40N  : (seedsArr + 40).toNat = sbuf.toNat + 80 := hAdd 40 40 40 40 rfl rfl (by decide)
  have hRead : ∀ p : UInt64, sbuf.toNat ≤ p.toNat → p.toNat + 8 ≤ sbuf.toNat + 104 →
      memReadU64 sPre.mem p = stSbuf.readU64 p := fun p h1 h2 => by
    rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hPreSbuf x ⟨by have := hx.1; omega, by have := hx.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
  have hNe0 : ∀ p : UInt64, 0 < p.toNat → p ≠ 0 := fun p hp hz => by have := congrArg UInt64.toNat hz; change p.toNat = 0 at this; omega
  have hSignersNe0 := hNe0 signersArr (by omega); have hSeedsNe0 := hNe0 seedsArr (by omega)
  have hSeedBufNe0 := hNe0 seedBuf (by omega); have hSeedBuf4Ne0 := hNe0 (seedBuf + 4) (by omega)
  have hDexKeyNe0 := hNe0 (AccountView.keyPtr dex) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  unfold cpiSignedBySeeds
  have hG1 : ((1 : UInt64) == 0 || (1 : UInt64) > MAX_CPI_SIGNERS || signersArr == 0) = false := by
    simp [beq_eq_false_iff_ne.mpr hSignersNe0, show ¬ ((1 : UInt64) > MAX_CPI_SIGNERS) by decide]
  rw [hG1, show (1 : UInt64).toNat = 1 from rfl]; unfold cpiSignedBySeedsLoop
  have hS0 : memReadU64 sPre.mem signersArr = seedsArr := by
    simpa [u64_add_0] using (hRead signersArr (by omega) (by omega)).trans (by rw [← u64_add_0 signersArr]; exact hSbufSig0)
  rw [hS0, (hRead (signersArr + 8) (by omega) (by omega)).trans hSbufSig1, hCidPre]
  have hG2 : ((3 : UInt64) > MAX_PDA_SEEDS || ((3 : UInt64) != 0 && seedsArr == 0) || s.callerProgramId.length != 32) = false := by
    simp [beq_eq_false_iff_ne.mpr hSeedsNe0, hCallerL, show ¬ ((3 : UInt64) > MAX_PDA_SEEDS) by decide]
  simp only [Bool.false_eq_true, ↓reduceIte, hG2, show (3 : UInt64).toNat = 3 from rfl]
  have hDecGroup : decodeSignerSeedGroup sPre.mem seedsArr 3 = some (pda3SeedsBytes tagU32 (accKey s dex) bump) := by
    unfold decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup
    have hE1 : memReadU64 sPre.mem (seedsArr + 8) = 4 := (hRead (seedsArr + 8) (by omega) (by omega)).trans hSbufSeed1
    have hE2 : memReadU64 sPre.mem (seedsArr + 16) = AccountView.keyPtr dex := (hRead (seedsArr + 16) (by omega) (by omega)).trans hSbufSeed2
    have hE3 : memReadU64 sPre.mem (seedsArr + 24) = 32 := (hRead (seedsArr + 24) (by omega) (by omega)).trans hSbufSeed3
    have hE4 : memReadU64 sPre.mem (seedsArr + 32) = seedBuf + 4 := (hRead (seedsArr + 32) (by omega) (by omega)).trans hSbufSeed4
    have hE5 : memReadU64 sPre.mem (seedsArr + 40) = 1 := (hRead (seedsArr + 40) (by omega) (by omega)).trans hSbufSeed5
    rw [show seedsArr + 16 + 16 = seedsArr + 32 from by rw [u64_add_assoc]; rfl,
        show seedsArr + 16 + 8 = seedsArr + 24 from by rw [u64_add_assoc]; rfl,
        show seedsArr + 32 + 8 = seedsArr + 40 from by rw [u64_add_assoc]; rfl,
        show memReadU64 sPre.mem seedsArr = seedBuf from by simpa [u64_add_0] using (hRead seedsArr (by omega) (by omega)).trans (by rw [← u64_add_0 seedsArr]; exact hSbufSeed0),
        hE1, hE2, hE3, hE4, hE5]
    have g1 : ((4 : UInt64) > MAX_PDA_SEED_LEN || ((4 : UInt64) != 0 && seedBuf == 0)) = false := by simp [beq_eq_false_iff_ne.mpr hSeedBufNe0, show ¬ ((4 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    have g2 : ((32 : UInt64) > MAX_PDA_SEED_LEN || ((32 : UInt64) != 0 && AccountView.keyPtr dex == 0)) = false := by simp [beq_eq_false_iff_ne.mpr hDexKeyNe0, show ¬ ((32 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    have g3 : ((1 : UInt64) > MAX_PDA_SEED_LEN || ((1 : UInt64) != 0 && seedBuf + 4 == 0)) = false := by simp [beq_eq_false_iff_ne.mpr hSeedBuf4Ne0, show ¬ ((1 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    simp only [g1, g2, g3, Bool.false_eq_true, ↓reduceIte, show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl]
    have hb0 : memReadBytes sPre.mem seedBuf 4 = u32ToLeBytes tagU32 := by
      rw [memReadBytes_eq_of_mem_eq sPre.mem stSbuf.mem seedBuf 4 (by omega) (fun x hx => hPreSbuf x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]
      exact memReadBytes_u32 stSbuf seedBuf tagU32 hSbufTag
    have hb1 : memReadBytes sPre.mem (AccountView.keyPtr dex) 32 = pubkeyToBytes (accKey s dex) := by
      have hdk := keyPtr_toNat_of_lt (a := dex) (by omega)
      rw [memReadBytes_eq_of_mem_eq sPre.mem s.mem (AccountView.keyPtr dex) 32 (by omega) (fun x hx => hPreAcc x (by have := hx.1; omega))]
      exact memReadBytes_pubkey s (AccountView.keyPtr dex)
    have hb2 : memReadBytes sPre.mem (seedBuf + 4) 1 = [bump] := by
      unfold memReadBytes memReadBytes; rw [hPreSbuf (seedBuf + 4) ⟨by omega, by omega⟩, hSbufBump]
    rw [hb0, hb1, hb2]; simp [pda3SeedsBytes, List.append_assoc]
  rw [hDecGroup]
  have hvk := keyPtr_toNat_of_lt (a := vaultPda) (by omega)
  have hVk : memReadBytes sPre.mem (AccountView.keyPtr vaultPda) 32 = pubkeyToBytes (accKey s vaultPda) := by
    rw [memReadBytes_eq_of_mem_eq sPre.mem s.mem (AccountView.keyPtr vaultPda) 32 (by omega) (fun x hx => hPreAcc x (by have := hx.1; omega))]
    exact memReadBytes_pubkey s (AccountView.keyPtr vaultPda)
  have hOff : LeanSVM.Ed25519.isOffCurveBytes (pubkeyToBytes (accKey s vaultPda)) = true :=
    (concreteIsOffCurvePda_iff_isOffCurveBytes (accKey s vaultPda)).mp hPdaOffCurve
  have hHash : Sha256.hash (pda3SeedsBytes tagU32 (accKey s dex) bump ++ (s.callerProgramId ++ pdaMarkerBytes)) =
      pubkeyToBytes (accKey s vaultPda) := by
    simpa [pdaDerive, List.append_assoc] using hPda
  rw [hVk, ← hPda]; simp [pdaDerive, hHash, hOff]

private def cpiExecTransferCheckedBody (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4Ptr 0; let mint ← loadU64 accs4Ptr 8
  let dest ← loadU64 accs4Ptr 16; let auth ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
  storeU8 data 0 12; storeU64 data 1 amount; storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) auth 0 1
  CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) auth
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let rc ← sysInvokeSignedC buf infos 4 signersPtr (if signersPtr == 0 then 0 else 1)
  SolanaM.require (rc == 0) rc

private theorem tokenTransferCheckedSigned_eq_body
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
    (do let sbuf ← stackAlloc 104
        storeU64 sbuf 0 src; storeU64 sbuf 8 mint; storeU64 sbuf 16 dst; storeU64 sbuf 24 pda
        let seedBuf := sbuf + 32; let seedsArr := sbuf + 40; let signersArr := sbuf + 88
        storeU32 seedBuf 0 tagU32; storeU8 seedBuf 4 bump
        storeU64 seedsArr 0 seedBuf; storeU64 seedsArr 8 4; storeU64 seedsArr 16 keySeedPtr
        storeU64 seedsArr 24 32; storeU64 seedsArr 32 (seedBuf + 4); storeU64 seedsArr 40 1
        storeU64 signersArr 0 seedsArr; storeU64 signersArr 8 3
        cpiExecTransferCheckedBody tokProg sbuf amt dec signersArr) := rfl

/-- **Constructive SPL Token v1 PDA-Signed `TransferChecked` Liveness (`tokenTransferCheckedSigned_succeeds`)**:
    Directly executes compiled `LeanSVM.CPI.tokenTransferCheckedSigned` under `defaultCpiHandler`
    via `LeanSVM.Verify.defaultCpiHandler_splTransferChecked_succeeds` (ZERO assumed `SplTokenV1LivenessLaw`!). -/
theorem tokenTransferCheckedSigned_succeeds
    {tokProg vaultPda mint destTok dex : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tagU32 : UInt32} {s : SvmState}
    (hCpi        : s.cpiHandler = defaultCpiHandler)
    (hSpLo       : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc    : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hDexHi      : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 < 2 ^ 64)
    (hTokHi      : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi    : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi     : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi     : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hVaultW     : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0)
    (hDestW      : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0)
    (hTokId      : accKey s tokProg = splTokenProgId)
    (hVaultOwn   : accOwner s vaultPda = splTokenProgId)
    (hMintOwn    : accOwner s mint = splTokenProgId)
    (hDestOwn    : accOwner s destTok = splTokenProgId)
    (hVaultSz    : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165)
    (hMintSz     : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz     : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintInit   : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec    : s.mem (AccountView.dataPtr mint + 44) = dec)
    (hVaultSt    : s.mem (AccountView.dataPtr vaultPda + 108) = 1)
    (hDestSt     : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint  : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint)
    (hDestMint   : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN    : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0)
    (hDestNN     : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultAuth  : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hKeyNe      : accKey s vaultPda ≠ accKey s destTok)
    (hMintNeDest : accKey s mint ≠ accKey s destTok)
    (hDisjBal    : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hBal        : amount.toNat ≤ (splBalance s vaultPda).toNat)
    (hNoOv       : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda        : pdaDerive (pda3SeedsBytes tagU32 (accKey s dex) bump) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s',
      CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
        tagU32 (AccountView.keyPtr dex) bump s = .ok () s' ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨stSbuf, hSbufRun, hSbufSp, hSbufCpi, hSbufCid, hSbufAlloc,
    hSbuf0, hSbuf8, hSbuf16, hSbuf24, hSbufTag, hSbufBump,
    hSbufSeed0, hSbufSeed1, hSbufSeed2, hSbufSeed3, hSbufSeed4, hSbufSeed5,
    hSbufSig0, hSbufSig1, hSbufFrame⟩ :=
    writePda3Sbuf_spec s vaultPda mint destTok vaultPda tagU32 (AccountView.keyPtr dex) bump (by omega)
  let sbuf := s.stackSp - 104; let signersArr := sbuf + 88
  have hSbufNat : sbuf.toNat = s.stackSp.toNat - 104 := u64_sub_toNat_noWrap (by have : (104 : UInt64).toNat = 104 := rfl; omega)
  have hSbufSpN : stSbuf.stackSp.toNat = sbuf.toNat := congrArg UInt64.toNat hSbufSp
  obtain ⟨sPre, hBufRun, hPreCpi, hPreCid, hPreAl, hIxPk, hIxMp, hIxNm, hIxDp, hIxDl,
    hDataOp, hDataAmt, hDataDec, hMetasDec, hInfosDec, hILen0, hILen1, hILen2, hILen3, hBufOut⟩ :=
    writeTransferCheckedBuf_spec stSbuf tokProg vaultPda mint destTok vaultPda amount dec
      (by omega) (by omega) hVaultHi (by omega) hMintHi (by omega) hDestHi (by omega) hVaultHi (by omega)
  let buf := stSbuf.stackSp - 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
  have hBufNat : buf.toNat = s.stackSp.toNat - 448 := by
    have h344 : (344 : UInt64).toNat = 344 := rfl
    change (stSbuf.stackSp - 344).toNat = _; rw [u64_sub_toNat_noWrap (by omega)]; omega
  have hOff : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 344 → (buf + c).toNat = buf.toNat + n :=
    fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hAdd : ∀ (a b : UInt64) (na nb : Nat), a.toNat = na → b.toNat = nb → na + nb ≤ 344 →
      (buf + a + b).toNat = buf.toNat + (na + nb) := fun a b na nb ha hb hab => by
    have h1 := hOff a na ha (by omega); rw [u64_add_toNat_noWrap (by omega), h1, hb]; omega
  have hSigN : signersArr.toNat = sbuf.toNat + 88 := by have : (88 : UInt64).toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
  have hMetasN : metas.toNat = buf.toNat + 40 := hOff 40 40 rfl (by decide)
  have hInfosN : infos.toNat = buf.toNat + 104 := hOff 104 104 rfl (by decide)
  have hI56N   : (infos + 56).toNat = buf.toNat + 160 := hAdd 104 56 104 56 rfl rfl (by decide)
  have hI112N  : (infos + 112).toNat = buf.toNat + 216 := hAdd 104 112 104 112 rfl rfl (by decide)
  have hI168N  : (infos + 168).toNat = buf.toNat + 272 := hAdd 104 168 104 168 rfl rfl (by decide)
  change ∀ x : UInt64, ¬ inSpanNat sbuf 104 x → stSbuf.mem x = s.mem x at hSbufFrame
  change ∀ x : UInt64, ¬ inSpanNat buf 344 x → sPre.mem x = stSbuf.mem x at hBufOut
  have hPreSbufEq : ∀ x, inSpanNat sbuf 104 x → sPre.mem x = stSbuf.mem x := fun x hx => hBufOut x (fun hin => by have := hx.1; have := hin.2; omega)
  have hPreAccFrame : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s.mem x := fun x hx =>
    (hBufOut x (fun hin => by have := hin.2; omega)).trans (hSbufFrame x (fun hin => by have := hin.2; omega))
  have hStHi : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → stSbuf.mem x = s.mem x := fun x hx => hSbufFrame x (fun hin => by have := hin.2; omega)
  have hStAccEq : ∀ (a : AccountView), STACK_MEM_HI.toNat ≤ a.toNat → a.toNat + 88 < 2 ^ 64 →
      stSbuf.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) ∧
      stSbuf.mem (a + ABI.accIsSignerOffset) = s.mem (a + ABI.accIsSignerOffset) ∧
      stSbuf.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset) := fun a haHi haNW => by
    have c80 : ABI.accDataLenOffset.toNat = 80 := rfl; have c1 : ABI.accIsSignerOffset.toNat = 1 := rfl; have c2 : ABI.accIsWritableOffset.toNat = 2 := rfl
    exact ⟨readU64_of_eqHi hStHi (by rw [u64_add_toNat_noWrap (by omega), c80]; omega) (by rw [u64_add_toNat_noWrap (by omega), c80]; omega),
      hStHi _ (by rw [u64_add_toNat_noWrap (by omega), c1]; omega), hStHi _ (by rw [u64_add_toNat_noWrap (by omega), c2]; omega)⟩
  have hVaultAcc := hStAccEq vaultPda hVaultHi (by omega); have hMintAcc := hStAccEq mint hMintHi (by omega); have hDestAcc := hStAccEq destTok hDestHi (by omega)
  have hSignedBySeeds := pda3_signedBySeeds_ok s stSbuf sPre dex vaultPda tagU32 bump sbuf
    hCallerL (hPreCid.trans hSbufCid) (by omega) (by omega) hDexHi hDexNW hVaultHi (by omega)
    hPreSbufEq hPreAccFrame hSbufTag hSbufBump hSbufSeed0 hSbufSeed1 hSbufSeed2 hSbufSeed3
    hSbufSeed4 hSbufSeed5 hSbufSig0 hSbufSig1 hPda hPdaOffCurve
  have hNe0 : ∀ p : UInt64, 0 < p.toNat → p ≠ 0 := fun p hp hz => by have := congrArg UInt64.toNat hz; change p.toNat = 0 at this; omega
  have hSignersNe0 := hNe0 signersArr (by omega); have hMetasNe0 := hNe0 metas (by omega)
  have hBufNe0 := hNe0 buf (by omega); have hInfosNe0 := hNe0 infos (by omega)
  have hVDataNat := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
  have hMDataNat := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hDDataNat := dataPtr_toNat_of_lt (a := destTok) (by omega)
  have hSrc64Nat : (AccountView.dataPtr vaultPda + 64).toNat = (AccountView.dataPtr vaultPda).toNat + 64 := u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega)
  have hDst64Nat : (AccountView.dataPtr destTok + 64).toNat = (AccountView.dataPtr destTok).toNat + 64 := u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega)
  have hPreKeyEq : ∀ (a : AccountView), STACK_MEM_HI.toNat ≤ a.toNat → a.toNat + 88 < 2 ^ 64 →
      readPubkey sPre (AccountView.keyPtr a) = accKey s a := fun a ha hnw =>
    readPubkey_of_eqHi hPreAccFrame (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hPreOwnEq : ∀ (a : AccountView), STACK_MEM_HI.toNat ≤ a.toNat → a.toNat + 88 < 2 ^ 64 →
      readPubkey sPre (AccountView.ownerPtr a) = accOwner s a := fun a ha hnw =>
    readPubkey_of_eqHi hPreAccFrame (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)
  have hSrcBalPre : memReadU64 sPre.mem (AccountView.dataPtr vaultPda + 64) = splBalance s vaultPda := by
    rw [memReadU64_eq_readU64]; exact readU64_of_eqHi hPreAccFrame (by omega) (by omega)
  have hDstBalPre : memReadU64 sPre.mem (AccountView.dataPtr destTok + 64) = splBalance s destTok := by
    rw [memReadU64_eq_readU64]; exact readU64_of_eqHi hPreAccFrame (by omega) (by omega)
  let inv := decodeCpiInvocation sPre.mem buf infos 4 signersArr 1 sPre.callerProgramId sPre.txDataAllocated
  have hMetasList : decodeCpiMetas sPre.mem inv.metasPtr inv.metasLen.toNat =
      [ { pubkeyPtr := AccountView.keyPtr vaultPda, isWritable := true,  isSigner := false },
        { pubkeyPtr := AccountView.keyPtr mint,     isWritable := false, isSigner := false },
        { pubkeyPtr := AccountView.keyPtr destTok,  isWritable := true,  isSigner := false },
        { pubkeyPtr := AccountView.keyPtr vaultPda, isWritable := false, isSigner := true  } ] := by
    change decodeCpiMetas sPre.mem (memReadU64 sPre.mem (buf + 8)) (memReadU64 sPre.mem (buf + 16)).toNat = _
    rw [hIxMp, hIxNm, show (4 : UInt64).toNat = 4 from rfl]; exact hMetasDec
  let infoSrc : CpiAccountInfo :=
    { infoPtr := infos, keyPtr := AccountView.keyPtr vaultPda, lamportsPtr := vaultPda + ABI.accLamportsOffset,
      dataLen := 165, dataPtr := AccountView.dataPtr vaultPda, ownerPtr := AccountView.ownerPtr vaultPda,
      isSigner := s.mem (vaultPda + ABI.accIsSignerOffset) != 0, isWritable := true }
  let infoMint : CpiAccountInfo :=
    { infoPtr := infos + 56, keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
      dataLen := 82, dataPtr := AccountView.dataPtr mint, ownerPtr := AccountView.ownerPtr mint,
      isSigner := s.mem (mint + ABI.accIsSignerOffset) != 0, isWritable := s.mem (mint + ABI.accIsWritableOffset) != 0 }
  let infoDst : CpiAccountInfo :=
    { infoPtr := infos + 112, keyPtr := AccountView.keyPtr destTok, lamportsPtr := destTok + ABI.accLamportsOffset,
      dataLen := 165, dataPtr := AccountView.dataPtr destTok, ownerPtr := AccountView.ownerPtr destTok,
      isSigner := s.mem (destTok + ABI.accIsSignerOffset) != 0, isWritable := true }
  let infoAuth : CpiAccountInfo :=
    { infoPtr := infos + 168, keyPtr := AccountView.keyPtr vaultPda, lamportsPtr := vaultPda + ABI.accLamportsOffset,
      dataLen := 165, dataPtr := AccountView.dataPtr vaultPda, ownerPtr := AccountView.ownerPtr vaultPda,
      isSigner := s.mem (vaultPda + ABI.accIsSignerOffset) != 0, isWritable := true }
  have hInfosList : inv.infos = [infoSrc, infoMint, infoDst, infoAuth] := by
    dsimp only [inv, decodeCpiInvocation]
    rw [show (4 : UInt64).toNat = 4 from rfl, hInfosDec,
        hVaultAcc.1, hVaultAcc.2.1, hVaultAcc.2.2, hMintAcc.1, hMintAcc.2.1, hMintAcc.2.2,
        hDestAcc.1, hDestAcc.2.1, hDestAcc.2.2, hVaultSz, hMintSz, hDestSz, bne_iff_ne.mpr hVaultW, bne_iff_ne.mpr hDestW]
  have hNeVm : memEq32 sPre.mem (AccountView.keyPtr vaultPda) (AccountView.keyPtr destTok) = false :=
    Bool.eq_false_iff.mpr fun h => hKeyNe (by rw [← hPreKeyEq vaultPda hVaultHi (by omega), ← hPreKeyEq destTok hDestHi (by omega)]; exact (memEq32_iff_readPubkey ..).mp h)
  have hNeMd : memEq32 sPre.mem (AccountView.keyPtr mint) (AccountView.keyPtr destTok) = false :=
    Bool.eq_false_iff.mpr fun h => hMintNeDest (by rw [← hPreKeyEq mint hMintHi (by omega), ← hPreKeyEq destTok hDestHi (by omega)]; exact (memEq32_iff_readPubkey ..).mp h)
  have hPrivValid : cpiPrivilegesValid sPre.mem inv = true := by
    unfold cpiPrivilegesValid
    have hS : (inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0)) = false := by
      dsimp only [inv, decodeCpiInvocation]; simp [beq_eq_false_iff_ne.mpr hSignersNe0, show ¬ ((1 : UInt64) > MAX_CPI_SIGNERS) by decide]
    have hM : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = false := by
      change (memReadU64 sPre.mem (buf + 16) > 255 || (memReadU64 sPre.mem (buf + 16) != 0 && memReadU64 sPre.mem (buf + 8) == 0)) = false
      rw [hIxNm, hIxMp]; change ((4 : UInt64) > 255 || ((4 : UInt64) != 0 && metas == 0)) = false
      simp [beq_eq_false_iff_ne.mpr hMetasNe0, show ¬ ((4 : UInt64) > 255) by decide]
    have hM0 : (inv.metasLen == 0) = false := by change (memReadU64 sPre.mem (buf + 16) == 0) = false; rw [hIxNm]; decide
    simp only [hS, hM, hM0, Bool.false_eq_true, ↓reduceIte, hMetasList, hInfosList, List.all_cons, List.all_nil,
      List.find?_cons, Bool.and_true, infoSrc, memEq32_self, hNeVm, Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or, Bool.true_and]
    have hSb : cpiSignedBySeeds sPre.mem inv.callerProgramId (AccountView.keyPtr vaultPda) inv.seedsPtr inv.seedsLen = true := hSignedBySeeds
    cases memEq32 sPre.mem (AccountView.keyPtr vaultPda) (AccountView.keyPtr mint) <;> simp [infoMint, infoDst, memEq32_self, hNeMd, hSb]
  have hM4 : (inv.metasLen == 0 || inv.metasPtr == 0) = false := by
    change (memReadU64 sPre.mem (buf + 16) == 0 || memReadU64 sPre.mem (buf + 8) == 0) = false
    rw [hIxNm, hIxMp]; change ((4 : UInt64) == 0 || metas == 0) = false; simp [beq_eq_false_iff_ne.mpr hMetasNe0]
  have hW0 : cpiCalleeIsWritable sPre.mem inv 0 infoSrc = true := by unfold cpiCalleeIsWritable; simp [infoSrc, hM4, hMetasList, memEq32_self]
  have hW2 : cpiCalleeIsWritable sPre.mem inv 2 infoDst = true := by unfold cpiCalleeIsWritable; simp [infoDst, hM4, hMetasList, memEq32_self]
  have hS3 : cpiCalleeIsSigner sPre.mem inv 3 infoAuth = true := by
    unfold cpiCalleeIsSigner; have hSb : cpiSignedBySeeds sPre.mem inv.callerProgramId infoAuth.keyPtr inv.seedsPtr inv.seedsLen = true := hSignedBySeeds
    simp [infoAuth, hM4, hMetasList, memEq32_self, hSb]
  have hSrcOwn : memEq32 sPre.mem infoSrc.ownerPtr inv.progKeyPtr = true := by
    dsimp only [infoSrc, inv, decodeCpiInvocation]; rw [hIxPk, memEq32_iff_readPubkey, hPreOwnEq vaultPda hVaultHi (by omega), hPreKeyEq tokProg hTokHi hTokNW]; exact hVaultOwn.trans hTokId.symm
  have hMintOwn' : memEq32 sPre.mem infoMint.ownerPtr inv.progKeyPtr = true := by
    dsimp only [infoMint, inv, decodeCpiInvocation]; rw [hIxPk, memEq32_iff_readPubkey, hPreOwnEq mint hMintHi (by omega), hPreKeyEq tokProg hTokHi hTokNW]; exact hMintOwn.trans hTokId.symm
  have hDstOwn : memEq32 sPre.mem infoDst.ownerPtr inv.progKeyPtr = true := by
    dsimp only [infoDst, inv, decodeCpiInvocation]; rw [hIxPk, memEq32_iff_readPubkey, hPreOwnEq destTok hDestHi (by omega), hPreKeyEq tokProg hTokHi hTokNW]; exact hDestOwn.trans hTokId.symm
  have hCpiOk := defaultCpiHandler_splTransferChecked_succeeds sPre.mem inv infoSrc infoMint infoDst infoAuth []
    (by rw [isSplTokenV1Inv_iff_readPubkey]; change readPubkey sPre (memReadU64 sPre.mem buf) = _; rw [hIxPk, hPreKeyEq tokProg hTokHi hTokNW]; exact hTokId)
    (by change (memReadU64 sPre.mem (buf + 32)) ≥ 10; rw [hIxDl]; decide)
    (by change sPre.mem (memReadU64 sPre.mem (buf + 24)) = 12; rw [hIxDp]; exact hDataOp)
    hInfosList hW0 hW2 hS3 hSrcOwn hMintOwn' hDstOwn rfl rfl rfl
    (by dsimp only [infoMint]; exact (hPreAccFrame _ (by rw [u64_add_toNat_noWrap (by have : (45 : UInt64).toNat = 45 := rfl; omega)]; omega)).trans hMintInit)
    (by dsimp only [infoMint, inv, decodeCpiInvocation]; rw [hIxDp, hDataDec]; exact (hPreAccFrame _ (by rw [u64_add_toNat_noWrap (by have : (44 : UInt64).toNat = 44 := rfl; omega)]; omega)).trans hMintDec)
    (by dsimp only [infoSrc]; exact (hPreAccFrame _ (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; omega)).trans hVaultSt)
    (by dsimp only [infoDst]; exact (hPreAccFrame _ (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; omega)).trans hDestSt)
    (by dsimp only [infoSrc, infoMint]; rw [memEq32_iff_readPubkey, readPubkey_of_eqHi hPreAccFrame (by omega) (by omega), hVaultMint, hPreKeyEq mint hMintHi (by omega)])
    (by dsimp only [infoSrc, infoDst]; rw [memEq32_iff_readPubkey, readPubkey_of_eqHi hPreAccFrame (by omega) (by omega), readPubkey_of_eqHi hPreAccFrame (by omega) (by omega), hVaultMint, hDestMint])
    (by dsimp only [infoSrc]; rw [memReadU32_eq_readU32, readU32_of_eqHi hPreAccFrame (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega)]; exact hVaultNN)
    (by dsimp only [infoDst]; rw [memReadU32_eq_readU32, readU32_of_eqHi hPreAccFrame (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega)]; exact hDestNN)
    (by dsimp only [infoSrc, infoAuth]; rw [memEq32_iff_readPubkey, readPubkey_of_eqHi hPreAccFrame (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega), hVaultAuth, hPreKeyEq vaultPda hVaultHi (by omega)])
    hNeVm hDisjBal (by dsimp only [infoSrc]; omega) (by dsimp only [infoDst]; omega)
    (by dsimp only [infoSrc, inv, decodeCpiInvocation]; rw [hIxDp, hDataAmt, hSrcBalPre]; exact hBal)
    (by dsimp only [infoDst, inv, decodeCpiInvocation]; rw [hIxDp, hDataAmt, hDstBalPre]; exact hNoOv)
  dsimp only [infoSrc, infoDst] at hCpiOk
  rw [show inv.dataPtr = data from hIxDp, hDataAmt, hSrcBalPre, hDstBalPre] at hCpiOk
  let proposedMem := memWriteU64 (memWriteU64 sPre.mem (AccountView.dataPtr vaultPda + 64) (splBalance s vaultPda - amount))
    (AccountView.dataPtr destTok + 64) (splBalance s destTok + amount)
  have hPropOut : ∀ x, ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x → ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → proposedMem x = sPre.mem x :=
    fun x hnv hnd => by dsimp only [proposedMem]; rw [memWriteU64_outside _ _ x _ (by omega) hnd, memWriteU64_outside _ _ x _ (by omega) hnv]
  have hGrowth0 : cpiTotalDataIncrease sPre.mem proposedMem inv inv.infos = 0 := by
    have hIL : ∀ p : Ptr, p.toNat + 24 ≤ STACK_MEM_HI.toNat → memReadU64 proposedMem (p + 16) = memReadU64 sPre.mem (p + 16) := fun p hp => by
      have hp16 : (p + 16).toNat = p.toNat + 16 := by have : (16 : UInt64).toNat = 16 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
      have hEq := readU64_eq_of_memEqRange (s1 := { sPre with mem := proposedMem }) (s2 := sPre) (a := p + 16) (by omega)
        (fun x hx => hPropOut x (inSpan_disjoint_right (by have : (8 : UInt64).toNat = 8 := rfl; omega) hx)
          (inSpan_disjoint_right (by have : (8 : UInt64).toNat = 8 := rfl; omega) hx))
      rw [memReadU64_eq_readU64, ← hEq]; rfl
    rw [hInfosList]; unfold cpiTotalDataIncrease cpiTotalDataIncrease cpiTotalDataIncrease cpiTotalDataIncrease cpiTotalDataIncrease
    dsimp only [infoSrc, infoMint, infoDst, infoAuth]
    rw [(hIL infos (by omega)).trans (hILen0.trans (hVaultAcc.1.trans hVaultSz)),
        (hIL (infos + 56) (by omega)).trans (hILen1.trans (hMintAcc.1.trans hMintSz)),
        (hIL (infos + 112) (by omega)).trans (hILen2.trans (hDestAcc.1.trans hDestSz)),
        (hIL (infos + 168) (by omega)).trans (hILen3.trans (hVaultAcc.1.trans hVaultSz))]; simp
  let windows := inv.infos.filterMap (cpiWriteWindowOf sPre.mem proposedMem inv)
  let sPost : SvmState := { sPre with mem := fun a => if windows.any (·.contains a) then proposedMem a else sPre.mem a, txDataAllocated := sPre.txDataAllocated + 0 }
  have hSysOk : sysInvokeSignedC buf infos 4 signersArr 1 sPre = .ok 0 sPost := by
    unfold sysInvokeSignedC
    have hBad : (buf == 0 || ((4 : UInt64) != 0 && infos == 0) || (4 : UInt64) > 255) = false := by
      simp [beq_eq_false_iff_ne.mpr hBufNe0, beq_eq_false_iff_ne.mpr hInfosNe0]
    simp only [hBad, Bool.false_eq_true, ↓reduceIte]
    change (if !cpiPrivilegesValid sPre.mem inv then _ else _) = _; rw [hPrivValid]
    have hCpiPre : sPre.cpiHandler = defaultCpiHandler := hPreCpi.trans (hSbufCpi.trans hCpi)
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (let r := sPre.cpiHandler sPre.mem inv
      if (r.1 != 0) = true then SvmStep.ok r.1 sPre else
        let newAlloc := sPre.txDataAllocated + cpiTotalDataIncrease sPre.mem r.2 inv inv.infos
        if (decide (newAlloc < sPre.txDataAllocated) || decide (newAlloc > MAX_TX_DATA_ALLOC)) = true then SvmStep.ok 1 sPre
        else SvmStep.ok 0 { sPre with mem := fun a => if ((List.filterMap (cpiWriteWindowOf sPre.mem r.2 inv) inv.infos).any fun x => x.contains a) = true then r.2 a else sPre.mem a, txDataAllocated := newAlloc }) = _
    rw [hCpiPre, hCpiOk.1]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    change (let newAlloc := sPre.txDataAllocated + cpiTotalDataIncrease sPre.mem proposedMem inv inv.infos
      if (decide (newAlloc < sPre.txDataAllocated) || decide (newAlloc > MAX_TX_DATA_ALLOC)) = true then SvmStep.ok 1 sPre else _) = _
    rw [hGrowth0]
    have hAllocOk : (sPre.txDataAllocated + 0 < sPre.txDataAllocated || sPre.txDataAllocated + 0 > MAX_TX_DATA_ALLOC) = false := by
      rw [u64_add_0, hPreAl, hSbufAlloc]; simp [UInt64.lt_irrefl, UInt64.not_lt.mpr hTxAlloc]
    simp only [hAllocOk, Bool.false_eq_true, ↓reduceIte]; dsimp only [sPost, windows, proposedMem]; rw [hCpiPre]
  have hPostMemEq : ∀ a : UInt64, sPost.mem a = proposedMem a := fun a => by
    dsimp only [sPost, windows]; rw [filterMap_any_contains_eq_cpiAddrWritable]
    change (if cpiAddrWritable sPre.mem proposedMem inv a = true then proposedMem a else sPre.mem a) = proposedMem a
    by_cases hV : inSpan (AccountView.dataPtr vaultPda + 64) 8 a
    · have hWr := cpiAddrWritable_of_owned_data sPre.mem proposedMem inv infoSrc a (by rw [hInfosList]; simp)
        (cpiMetaAllowsWrite_of_calleeWritable sPre.mem inv 0 infoSrc hW0) hSrcOwn (by dsimp only [infoSrc]; decide)
        (by dsimp only [infoSrc]; apply UInt64.lt_iff_toNat_lt.mpr; rw [u64_sub_toNat_noWrap (by have := hV.1; omega)]
            have := hV.2; have : (8 : UInt64).toNat = 8 := rfl; have : (165 : UInt64).toNat = 165 := rfl; omega)
      rw [hWr]; rfl
    · by_cases hD : inSpan (AccountView.dataPtr destTok + 64) 8 a
      · have hWr := cpiAddrWritable_of_owned_data sPre.mem proposedMem inv infoDst a (by rw [hInfosList]; simp)
          (cpiMetaAllowsWrite_of_calleeWritable sPre.mem inv 2 infoDst hW2) hDstOwn (by dsimp only [infoDst]; decide)
          (by dsimp only [infoDst]; apply UInt64.lt_iff_toNat_lt.mpr; rw [u64_sub_toNat_noWrap (by have := hD.1; omega)]
              have := hD.2; have : (8 : UInt64).toNat = 8 := rfl; have : (165 : UInt64).toNat = 165 := rfl; omega)
        rw [hWr]; rfl
      · rw [hPropOut a hV hD]; split <;> rfl
  have hExecCpi : cpiExecTransferCheckedBody tokProg sbuf amount dec signersArr stSbuf = .ok () sPost := by
    have hSgLen : (if signersArr == 0 then (0 : UInt64) else 1) = 1 := by simp [beq_eq_false_iff_ne.mpr hSignersNe0]
    unfold cpiExecTransferCheckedBody
    refine step_ok ((loadU64_ok_iff ..).mpr ⟨hSbuf0.symm, rfl⟩) (step_ok ((loadU64_ok_iff ..).mpr ⟨hSbuf8.symm, rfl⟩)
      (step_ok ((loadU64_ok_iff ..).mpr ⟨hSbuf16.symm, rfl⟩) (step_ok ((loadU64_ok_iff ..).mpr ⟨hSbuf24.symm, rfl⟩)
      (hBufRun (fun b inf => do let rc ← sysInvokeSignedC b inf 4 signersArr (if signersArr == 0 then 0 else 1); SolanaM.require (rc == 0) rc)
        () sPost (by rw [hSgLen]; exact step_ok hSysOk ((require_ok_iff ..).mpr ⟨rfl, rfl⟩))))))
  refine ⟨sPost, by rw [tokenTransferCheckedSigned_eq_body]; exact hSbufRun (fun sb sg => cpiExecTransferCheckedBody tokProg sb amount dec sg) () sPost hExecCpi,
    by unfold splBalance SPL_TOKEN_AMOUNT_OFF; rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := { sPre with mem := proposedMem }) (by omega) (fun x _ => hPostMemEq x), ← memReadU64_eq_readU64]; exact hCpiOk.2.1,
    by unfold splBalance SPL_TOKEN_AMOUNT_OFF; rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := { sPre with mem := proposedMem }) (by omega) (fun x _ => hPostMemEq x), ← memReadU64_eq_readU64]; exact hCpiOk.2.2,
    fun x hx hnv hnd => by rw [hPostMemEq x, hPropOut x hnv hnd, hPreAccFrame x hx]⟩

/-! ===========================================================================
    SECTION 3: ACTIVE `0..8`-LEG FRESHNESS & P7 HANDLER-LEVEL WITHDRAWAL LIVENESS
    =========================================================================== -/

/-- Pure `Nat` specification matching `Program.computeMarginWithFloor`. -/
def specMarginWithFloor (effRaw markP mmBps floor : UInt64) : Nat :=
  if effRaw == 0 then 0
  else
    let notional := (effRaw.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat
    let req := (notional * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
    max req floor.toNat

private theorem mulDiv64_preserves_env {a b denom q : UInt64} {s s' : SvmState}
    (h : Math.mulDiv64 a b denom s = .ok q s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.txDataAllocated = s.txDataAllocated ∧ s'.slot = s.slot := by
  rcases mulDiv64_state_eq a b denom q s s' h with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem mulDiv64Ceil_preserves_env {a b denom q : UInt64} {s s' : SvmState}
    (h : Math.mulDiv64Ceil a b denom s = .ok q s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.txDataAllocated = s.txDataAllocated ∧ s'.slot = s.slot := by
  unfold Math.mulDiv64Ceil at h
  rcases (do_require_bind_ok ..).mp h with ⟨_, h1⟩
  rcases (do_ite_ok_iff ..).mp h1 with ⟨_, h0⟩ | ⟨_, h1⟩
  · rcases (do_pure_ok_iff ..).mp h0 with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases (do_bind_ok_iff ..).mp h1 with ⟨q0, s1, hmd, h2⟩
    have hEnv := mulDiv64_preserves_env hmd
    have hFin : ∀ c [Decidable c], (if c then Pure.pure q0 else checkedAdd64 q0 1) s1 = .ok q s' → s' = s1 := fun c _ hIf => by
      rcases (do_ite_ok_iff ..).mp hIf with ⟨_, hp⟩ | ⟨_, ha⟩
      · exact ((do_pure_ok_iff ..).mp hp).2
      · exact ((checkedAdd64_ok_iff ..).mp ha).2.2.2
    rcases (do_ite_ok_iff ..).mp h2 with ⟨_, ht⟩ | ⟨_, he⟩
    · rw [hFin _ ht]; exact hEnv
    · rw [hFin _ he]; exact hEnv

private theorem computeMarginWithFloor_succeeds
    (effRaw markP mmBps floor : UInt64) (s : SvmState)
    (hSpLo : 16 ≤ s.stackSp.toNat) (_hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNoOv1 : (effRaw.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hNoOv2 : (((effRaw.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat +
                BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64) :
    ∃ r s', Program.computeMarginWithFloor effRaw markP mmBps floor s = .ok r s' ∧
      r.toNat = specMarginWithFloor effRaw markP mmBps floor ∧
      s.stackSp.toNat - 16 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
      s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.txDataAllocated = s.txDataAllocated := by
  unfold Program.computeMarginWithFloor Program.computeMarginReq specMarginWithFloor
  by_cases hz : effRaw == 0
  · simp only [hz, ↓reduceIte, Pure.pure, SolanaM.pure]
    exact ⟨0, s, rfl, rfl, by omega, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl⟩
  · have hzF : (effRaw == 0) = false := Bool.eq_false_iff.mpr hz
    simp only [hzF, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨n1, s1, hmd1, hn1, hsp1, hmem1⟩ :=
      Math.mulDiv64Ceil_succeeds effRaw markP POS_SCALE s (by decide) hNoOv1 (by omega)
    have hEnv1 := mulDiv64Ceil_preserves_env hmd1
    have hSp1B : s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hsp1 with he | he
      · rw [he]; omega
      · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    obtain ⟨r0, s2, hmd2, hr0, hsp2, hmem2⟩ :=
      Math.mulDiv64Ceil_succeeds n1 mmBps BPS_DEN s1 (by decide) (by rw [hn1]; exact hNoOv2) (by omega)
    have hEnv2 := mulDiv64Ceil_preserves_env hmd2
    have hSp2B : s.stackSp.toNat - 16 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ s.stackSp.toNat := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hsp2 with he | he
      · rw [he]; omega
      · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    refine ⟨if r0 < floor then floor else r0, s2, step_ok (step_ok hmd1 hmd2) rfl, ?_, hSp2B.1, hSp2B.2,
      fun x hx => (hmem2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))).trans (hmem1 x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))),
      hEnv2.1.trans hEnv1.1, hEnv2.2.1.trans hEnv1.2.1, hEnv2.2.2.1.trans hEnv1.2.2.1⟩
    by_cases hlt : r0 < floor
    · have hltN := UInt64.lt_iff_toNat_lt.mp hlt; simp only [hlt, ↓reduceIte]; rw [hr0, hn1] at hltN; omega
    · have hgeN : floor.toNat ≤ r0.toNat := Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
      simp only [hlt, ↓reduceIte]; rw [hr0, hn1] at hgeN ⊢; omega

/-- Trailing accounts chain starting at `start` via `AccountView.nextCursor`, all non-dup. -/
inductive TrailAccChain (s : SvmState) : Ptr → List AccountView → Prop where
  | nil (p : Ptr) : TrailAccChain s p []
  | cons (a : AccountView) (nxt : Ptr) (rest : List AccountView)
      (hNonDup : s.mem a = ABI.nonDupMarker)
      (hNext : AccountView.nextCursor a s = .ok nxt s)
      (hRest : TrailAccChain s nxt rest) :
      TrailAccChain s a (a :: rest)

private theorem findMktInTrailLoop_succeeds
    (s : SvmState) (start lpKey : Ptr) (trailAccs : List AccountView)
    (hChain : TrailAccChain s start trailAccs) (hLenLt : trailAccs.length < 2 ^ 64)
    (hEx : ∃ m ∈ trailAccs, accKey s m = readPubkey s lpKey)
    (hAllNe0 : ∀ m ∈ trailAccs, m ≠ 0) :
    ∃ m ∈ trailAccs, m ≠ 0 ∧ accKey s m = readPubkey s lpKey ∧
      Program.findMktInTrailLoop start lpKey (UInt64.ofNat trailAccs.length) s = .ok m s := by
  induction hChain with
  | nil _ => rcases hEx with ⟨_, hm, _⟩; cases hm
  | cons a nxt rest hNonDup hNext hRest ih =>
    have hLenRest : rest.length < 2 ^ 64 := by simp only [List.length_cons] at hLenLt; omega
    have hRemNat : (UInt64.ofNat (a :: rest).length).toNat = rest.length + 1 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt]; rfl
    have hRemGt0 : UInt64.ofNat (a :: rest).length > 0 := UInt64.lt_iff_toNat_lt.mpr (by rw [hRemNat]; change 0 < rest.length + 1; omega)
    have hSub1 : UInt64.ofNat (a :: rest).length - 1 = UInt64.ofNat rest.length := UInt64.toNat_inj.mp (by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [u64_sub_toNat_noWrap (by rw [hRemNat, h1]; omega), hRemNat, h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenRest]; omega)
    have hNd : (s.readU8 a == ABI.nonDupMarker) = true := by change (s.mem a == ABI.nonDupMarker) = true; rw [hNonDup]; rfl
    by_cases hEq : accKey s a = readPubkey s lpKey
    · refine ⟨a, List.mem_cons_self .., hAllNe0 a (List.mem_cons_self ..), hEq, ?_⟩
      unfold Program.findMktInTrailLoop; simp only [hRemGt0, ↓reduceDIte]
      refine step_ok ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) (by simp only [hNd, ↓reduceIte]; exact step_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hEq).symm, rfl⟩) rfl)
    · have hExRest : ∃ m ∈ rest, accKey s m = readPubkey s lpKey := by
        rcases hEx with ⟨m, hm, hmk⟩; rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd hmk hEq
        · exact ⟨m, hm', hmk⟩
      obtain ⟨m, hm, hmNe0, hmk, hRec⟩ := ih hLenRest hExRest (fun x hx => hAllNe0 x (List.mem_cons_of_mem a hx))
      refine ⟨m, List.mem_cons_of_mem a hm, hmNe0, hmk, ?_⟩
      unfold Program.findMktInTrailLoop; simp only [hRemGt0, ↓reduceDIte]
      refine step_ok ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) (by
        simp only [hNd, ↓reduceIte]
        exact step_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false hEq).symm, rfl⟩) (by
          simp only [Bool.false_eq_true, ↓reduceIte]; exact step_ok hNext (by rw [hSub1]; exact hRec)))

/-- Exact freshness & margin-coherence precondition for a single portfolio leg `lp` against a
    live `Market` account `mkt` at `curSlot` (with `requireLocked = true`). -/
structure LegFreshAgainstMkt (s : SvmState) (lp : Ptr) (mkt : AccountView)
    (progId : Ptr) (curSlot : UInt64) : Prop where
  mktOwner      : accOwner s mkt = readPubkey s progId
  mktDataLen    : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size
  mktMagic      : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  notBankrupt   : s.mem (lp + LegOff.bankruptMark) = 0
  entryKEq      :
    let side := s.mem (lp + LegOff.side)
    s.readU64 (lp + LegOff.entryK) =
      s.readU64 (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
  postOracOk    :
    s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) ≠ curSlot ∨
      s.mem (lp + LegOff.postOracle) = 1
  effRawNoOv    :
    let side := s.mem (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let adl  := s.readU64 (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    rawB.toNat * adl.toNat / ADL_ONE.toNat < 2 ^ 64
  marginNoOv1   :
    let side   := s.mem (lp + LegOff.side)
    let rawB   := s.readU64 (lp + LegOff.rawBasis)
    let adl    := s.readU64 (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    let effRaw := UInt64.ofNat (rawB.toNat * adl.toNat / ADL_ONE.toNat)
    let markP  := s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)
    (effRaw.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64
  marginNoOv2   :
    let side   := s.mem (lp + LegOff.side)
    let rawB   := s.readU64 (lp + LegOff.rawBasis)
    let adl    := s.readU64 (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    let effRaw := UInt64.ofNat (rawB.toNat * adl.toNat / ADL_ONE.toNat)
    let markP  := s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)
    let mmBps  := s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)
    (((effRaw.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat +
      BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64
  cachedMmMatch :
    let side   := s.mem (lp + LegOff.side)
    let rawB   := s.readU64 (lp + LegOff.rawBasis)
    let adl    := s.readU64 (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    let effRaw := UInt64.ofNat (rawB.toNat * adl.toNat / ADL_ONE.toNat)
    let markP  := s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)
    let mmBps  := s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)
    let minMm  := s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)
    let exp0   := specMarginWithFloor effRaw markP mmBps minMm
    (s.readU64 (lp + LegOff.cachedMm)).toNat = if rawB.toNat > 0 ∧ exp0 < minMm.toNat then minMm.toNat else exp0

private theorem verifyLegFreshAgainstMkt_succeeds
    (pflData lp : Ptr) (mkt : AccountView) (progId curSlot : UInt64) (s : SvmState)
    (hSpLo : 24 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLpHi : s.stackSp.toNat ≤ lp.toNat) (hLpNW : lp.toNat + PflOff.legStride.toNat ≤ 2 ^ 64)
    (hFresh : LegFreshAgainstMkt s lp mkt progId curSlot) :
    ∃ s', Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot true s = .ok () s' ∧
      s.stackSp.toNat - 24 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
      s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.txDataAllocated = s.txDataAllocated := by
  let side := s.mem (lp + LegOff.side)
  let rawB := s.readU64 (lp + LegOff.rawBasis)
  let adlSide := s.readU64 (AccountView.dataPtr mkt + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
  let markP := s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)
  let mmBps := s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)
  let minMm := s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)
  have hOracOk : (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) != curSlot || s.mem (lp + LegOff.postOracle) == 1) = true :=
    hFresh.postOracOk.elim (fun hne => by simp [bne_iff_ne.mpr hne]) (fun hp1 => by simp [hp1])
  obtain ⟨effRaw, s1, hmd, hEffNat, hsp1, hmem1⟩ :=
    Math.mulDiv64_succeeds rawB adlSide ADL_ONE s (by decide) hFresh.effRawNoOv (by omega)
  have hEnv1 := mulDiv64_preserves_env hmd
  have hSp1B : s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hsp1 with he | he
    · rw [he]; omega
    · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
  have hEffEq : effRaw = UInt64.ofNat (rawB.toNat * adlSide.toNat / ADL_ONE.toNat) :=
    UInt64.toNat_inj.mp (by rw [hEffNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFresh.effRawNoOv])
  obtain ⟨expMm0, s2, hcm, hExpNat, hSp2Lo, hSp2Hi, hmem2, hCpi2, hCid2, hAl2⟩ :=
    computeMarginWithFloor_succeeds effRaw markP mmBps minMm s1 (by omega) (by omega)
      (by rw [hEffEq]; exact hFresh.marginNoOv1) (by rw [hEffEq]; exact hFresh.marginNoOv2)
  have hFrame2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s2.mem x = s.mem x := fun x hx =>
    (hmem2 x (by omega)).trans (hmem1 x (Or.inr (UInt64.le_iff_toNat_le.mpr hx)))
  have hCmOff : LegOff.cachedMm.toNat = 72 := rfl; have hLegSz : PflOff.legStride.toNat = 104 := rfl
  let expMm := if rawB > 0 && expMm0 < minMm then minMm else expMm0
  have hExpEq : s2.readU64 (lp + LegOff.cachedMm) = expMm := by
    rw [readU64_of_eqHi hFrame2 (by rw [u64_add_toNat_noWrap (by omega), hCmOff]; omega) (by rw [u64_add_toNat_noWrap (by omega), hCmOff]; omega)]
    apply UInt64.toNat_inj.mp
    have hM := hFresh.cachedMmMatch
    dsimp only [side, rawB, adlSide, markP, mmBps, minMm] at hM ⊢
    rw [← hEffEq, ← hExpNat] at hM
    rw [hM]; dsimp only [expMm]
    by_cases hC : rawB.toNat > 0 ∧ expMm0.toNat < minMm.toNat
    · have hU : 0 < rawB ∧ expMm0 < minMm :=
        ⟨UInt64.lt_iff_toNat_lt.mpr (by change (0 : UInt64).toNat < _; exact hC.1), UInt64.lt_iff_toNat_lt.mpr hC.2⟩
      dsimp only [rawB, minMm] at hC hU ⊢
      simp [hC, hU]
    · have hU : ¬ (0 < rawB ∧ expMm0 < minMm) := fun ⟨h1, h2⟩ =>
        hC ⟨UInt64.lt_iff_toNat_lt.mp h1, UInt64.lt_iff_toNat_lt.mp h2⟩
      dsimp only [rawB, minMm] at hC hU ⊢
      simp [hC, hU]
  refine ⟨s2, ?_, by omega, by omega, hFrame2, hCpi2.trans hEnv1.1, hCid2.trans hEnv1.2.1, hAl2.trans hEnv1.2.2.1⟩
  unfold Program.verifyLegFreshAgainstMkt
  refine step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hFresh.mktOwner, rfl⟩) ?_
  refine step_ld64 (step_req (by rw [hFresh.mktDataLen]; rfl) (step_ld32 (step_req (by rw [hFresh.mktMagic]; rfl) ?_)))
  refine step_ld8 (step_ld64 (step_ld64 (step_ld8 ?_)))
  simp only [Bool.or_true, ↓reduceIte]
  refine step_req (by change (s.mem (lp + LegOff.bankruptMark) == 0) = true; simp [hFresh.notBankrupt]) ?_
  refine step_req (by rw [hFresh.entryKEq]; exact beq_self_eq_true _) ?_
  refine step_ld64 (step_ld8 (step_req hOracOk (step_ld64 (step_ld64 (step_ld64 (step_ld64 (step_ld64 ?_)))))))
  exact step_ok hmd (step_ok hcm (step_ld64 ((require_ok_iff ..).mpr ⟨by rw [hExpEq]; exact beq_self_eq_true _, rfl⟩)))

private theorem computeMarginWithFloor_memAbove (effQty markPrice bps floor r : UInt64) (s s' : SvmState)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.computeMarginWithFloor effQty markPrice bps floor s = .ok r s') :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold Program.computeMarginWithFloor Program.computeMarginReq at h
  split at h
  · rcases (do_pure_ok_iff ..).mp h with ⟨_, rfl⟩; exact fun _ _ => rfl
  · rcases (do_bind_ok_iff ..).mp h with ⟨n2, s2, hReq, hPure⟩
    rcases (do_pure_ok_iff ..).mp hPure with ⟨_, rfl⟩
    rcases (do_bind_ok_iff ..).mp hReq with ⟨n1, s1, h1, h3⟩
    have ⟨_, _, _, _, _, hSt1, _, hAbv1, _⟩ := MathSpecs.mulDiv64Ceil_full_spec effQty markPrice POS_SCALE n1 s s1 ⟨by omega, hSpHi⟩ h1
    have ⟨_, _, _, _, _, _, _, hAbv2, _⟩ := MathSpecs.mulDiv64Ceil_full_spec n1 bps BPS_DEN n2 s1 s' ⟨by have := hSt1.1; omega, Nat.le_trans hSt1.2 hSpHi⟩ h3
    intro x hx
    exact (hAbv2 x (UInt64.le_iff_toNat_le.mpr hx)).trans (hAbv1 x (UInt64.le_iff_toNat_le.mpr hx))

/-- **Compiled PDD Theorem (`verifyLegFreshAgainstMkt_active_margin_ge_minMm`)**:
    Directly on compiled `Program.verifyLegFreshAgainstMkt`:
    whenever a non-bankrupt leg (or any leg under `requireLocked = true`) with `rawB > 0`
    passes live ADL/margin verification, `cachedMm ≥ minMm` holds unconditionally —
    even if post-ADL `effRaw = floor(rawB * adlSide / ADL_ONE)` truncates to `0`! -/
theorem verifyLegFreshAgainstMkt_active_margin_ge_minMm
    {pflData lp mkt progId curSlot : UInt64} {requireLocked : Bool} {s s' : SvmState}
    (hActive : s.mem (lp + LegOff.bankruptMark) = 0 ∨ requireLocked = true)
    (hRawPos : 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat)
    (h : Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot requireLocked s = .ok () s') :
    (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)).toNat ≤
      (s'.readU64 (lp + LegOff.cachedMm)).toNat ∧
    (24 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
     ACC_MEM_LO.toNat ≤ lp.toNat → lp.toNat + PflOff.legStride.toNat ≤ 2 ^ 64 →
     (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)).toNat ≤
       (s.readU64 (lp + LegOff.cachedMm)).toNat) := by
  unfold Program.verifyLegFreshAgainstMkt at h
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s0, hOwn, h⟩
  rcases (prog_requireKeyEq_ok_iff ..).mp hOwn with ⟨_, hS0⟩; subst s0
  unfold AccountView.dataLen at h
  rcases (do_bind_ok_iff ..).mp h with ⟨_, s0, hDL, h⟩; rcases do_rawReadU64_ok hDL with ⟨rfl, hS0⟩; subst s0
  rcases (do_require_bind_ok ..).mp h with ⟨_, h⟩
  rcases (do_bind_ok_iff ..).mp h with ⟨_, s0, hM, h⟩; rcases do_readU32_ok hM with ⟨rfl, hS0⟩; subst s0
  rcases (do_require_bind_ok ..).mp h with ⟨_, h⟩
  have h := peel_ld8 h
  have h := peel_ld64 h
  have h := peel_ld64 h
  have h := peel_ld8 h
  have hBranch : ((s.readU8 (lp + LegOff.bankruptMark) == 0) || requireLocked) = true := by
    rcases hActive with hBk0 | hRL
    · have : s.readU8 (lp + LegOff.bankruptMark) = 0 := hBk0
      simp [this]
    · simp [hRL]
  simp only [hBranch, ↓reduceIte] at h
  rcases (do_require_bind_ok ..).mp h with ⟨_, h⟩
  rcases (do_require_bind_ok ..).mp h with ⟨_, h⟩
  have h := peel_ld64 h; have h := peel_ld8 h
  rcases (do_require_bind_ok ..).mp h with ⟨_, h⟩
  have h := peel_ld64 h; have h := peel_ld64 h; have h := peel_ld64 h; have h := peel_ld64 h; have h := peel_ld64 h
  rcases (do_bind_ok_iff ..).mp h with ⟨effRaw, s1, hMd, h⟩
  rcases (do_bind_ok_iff ..).mp h with ⟨expMm0, s2, hCm, h⟩
  rcases (do_bind_ok_iff ..).mp h with ⟨_, s3, hLdCm, h⟩; rcases do_readU64_ok hLdCm with ⟨rfl, hS3⟩; subst s3
  rcases (do_require_ok_iff ..).mp h with ⟨hEqExpB, hS'⟩; subst hS'
  have hCmEq := beq_iff_eq.mp hEqExpB
  have hRawGt : decide (s.readU64 (lp + LegOff.rawBasis) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by change (0 : UInt64).toNat < _; exact hRawPos))
  have hMinLe : (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)).toNat ≤
      (s'.readU64 (lp + LegOff.cachedMm)).toNat := by
    rw [hCmEq]
    by_cases hLt : expMm0 < s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)
    · have hC : (decide (s.readU64 (lp + LegOff.rawBasis) > 0) && decide (expMm0 < s.readU64 (AccountView.dataPtr mkt + MktOff.minMm))) = true := by
        simp [hRawGt, hLt]
      simp only [hC, ↓reduceIte]; exact Nat.le_refl _
    · have hC : (decide (s.readU64 (lp + LegOff.rawBasis) > 0) && decide (expMm0 < s.readU64 (AccountView.dataPtr mkt + MktOff.minMm))) = false := by
        simp [hRawGt, hLt]
      simp only [hC, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_of_not_lt fun hlt => hLt (UInt64.lt_iff_toNat_lt.mpr hlt)
  refine ⟨hMinLe, ?_⟩
  intro hSpLo hSpHi hLpLo hLpNW
  have ⟨_, _, _, _, hSt1, _, hAbv1, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ effRaw s s1 ⟨by omega, hSpHi⟩ hMd
  have hAbv2 := computeMarginWithFloor_memAbove effRaw _ _ _ expMm0 s1 s' (by have := hSt1.1; omega) (Nat.le_trans hSt1.2 hSpHi) hCm
  have hCmOff : LegOff.cachedMm.toNat = 72 := rfl; have hLegSz : PflOff.legStride.toNat = 104 := rfl
  have hAdd := u64_add_toNat_noWrap (a := lp) (b := LegOff.cachedMm) (by omega)
  have hEqCm : s'.readU64 (lp + LegOff.cachedMm) = s.readU64 (lp + LegOff.cachedMm) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx; have h8 : (8 : UInt64).toNat = 8 := rfl
      exact (hAbv2 x (by omega)).trans (hAbv1 x (UInt64.le_iff_toNat_le.mpr (by omega)))
  rwa [← hEqCm]

/-- Per-leg freshness precondition for `checkAllLegsFreshLoop` (`idx = 0..7`) on an arbitrary `0..8`-leg portfolio. -/
def ActiveLegsFresh (s : SvmState) (fData progId : Ptr) (curSlot : UInt64) (trailAccs : List AccountView) : Prop :=
  ∀ idx : Nat, idx < 8 →
    let lp := Program.legPtrAt fData (UInt64.ofNat idx)
    s.mem (lp + LegOff.active) ≠ 0 →
    s.mem (lp + LegOff.side) ≠ SIDE_FLAT →
      s.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧
      s.mem (lp + LegOff.bankruptMark) = 0 ∧
      (s.readU64 (lp + LegOff.cachedMm)).toNat ≤ (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
      (∃ m ∈ trailAccs, accKey s m = readPubkey s (lp + LegOff.market)) ∧
      (∀ m ∈ trailAccs, accKey s m = readPubkey s (lp + LegOff.market) → LegFreshAgainstMkt s lp m progId curSlot)

private theorem trailAccChain_of_memEqHi {s1 s2 : SvmState} {start : Ptr} {accs : List AccountView}
    (hChain : TrailAccChain s1 start accs) (hAllHi : ∀ a ∈ accs, STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64)
    (hEq : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s1.mem x) : TrailAccChain s2 start accs := by
  induction hChain with
  | nil p => exact .nil p
  | cons a nxt rest hND hNext _ ih =>
    have ha := hAllHi a (List.mem_cons_self ..); have c80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hNext2 : AccountView.nextCursor a s2 = .ok nxt s2 := by
      rw [nextCursor_ok_iff] at hNext ⊢
      refine ⟨rfl, ?_⟩
      rw [show s2.readU8 a = s1.readU8 a from hEq a ha.1,
          readU64_of_eqHi hEq (by rw [u64_add_toNat_noWrap (by omega), c80]; omega) (by rw [u64_add_toNat_noWrap (by omega), c80]; omega)]
      exact hNext.2
    exact .cons a nxt rest ((hEq a ha.1).trans hND) hNext2 (ih (fun x hx => hAllHi x (List.mem_cons_of_mem a hx)))

private theorem legFreshAgainstMkt_of_memEqHi {s1 s2 : SvmState} {lp : Ptr} {mkt : AccountView} {progId curSlot : UInt64}
    (hF : LegFreshAgainstMkt s1 lp mkt progId curSlot)
    (hLpHi : STACK_MEM_HI.toNat ≤ lp.toNat) (hLpNW : lp.toNat + PflOff.legStride.toNat ≤ 2 ^ 64)
    (hMktHi : STACK_MEM_HI.toNat ≤ mkt.toNat) (hMktNW : mkt.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64)
    (hPidHi : STACK_MEM_HI.toNat ≤ progId.toNat) (hPidNW : progId.toNat + 32 ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s1.mem x) :
    LegFreshAgainstMkt s2 lp mkt progId curSlot := by
  have hLS : PflOff.legStride.toNat = 104 := rfl; have hMS : MktOff.size.toNat = 400 := rfl
  have hMD := dataPtr_toNat_of_lt (a := mkt) (by omega)
  have hU64 : ∀ (b off : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + off.toNat + 8 ≤ 2 ^ 64 → s2.readU64 (b + off) = s1.readU64 (b + off) :=
    fun b off hb hnw => readU64_of_eqHi hEq (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hU8 : ∀ (b off : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + off.toNat < 2 ^ 64 → s2.mem (b + off) = s1.mem (b + off) :=
    fun b off hb hnw => hEq (b + off) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hSide := hU8 lp LegOff.side hLpHi (by have : LegOff.side.toNat = 1 := rfl; omega)
  have hKOff : (if s1.mem (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort).toNat + 8 ≤ 400 := by split <;> decide
  have hAOff : (if s1.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ 400 := by split <;> decide
  have hRawB := hU64 lp LegOff.rawBasis hLpHi (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega)
  have hAdlS := hU64 (AccountView.dataPtr mkt) (if s1.mem (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) (by omega) (by omega)
  have hMarkP := hU64 (AccountView.dataPtr mkt) MktOff.markPrice (by omega) (by have : MktOff.markPrice.toNat + 8 ≤ 400 := (by decide); omega)
  have hMmBps := hU64 (AccountView.dataPtr mkt) MktOff.mmBps (by omega) (by have : MktOff.mmBps.toNat + 8 ≤ 400 := (by decide); omega)
  have hMinMm := hU64 (AccountView.dataPtr mkt) MktOff.minMm (by omega) (by have : MktOff.minMm.toNat + 8 ≤ 400 := (by decide); omega)
  exact
    { mktOwner := by unfold accOwner; rw [readPubkey_of_eqHi hEq (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega), readPubkey_of_eqHi hEq hPidHi hPidNW]; exact hF.mktOwner
      mktDataLen := (hU64 mkt ABI.accDataLenOffset hMktHi (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hF.mktDataLen
      mktMagic := (readU32_of_eqHi hEq (by rw [u64_add_toNat_noWrap (by have : MktOff.magic.toNat = 0 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : MktOff.magic.toNat = 0 := rfl; omega)]; have : MktOff.magic.toNat = 0 := rfl; omega)).trans hF.mktMagic
      notBankrupt := (hU8 lp LegOff.bankruptMark hLpHi (by have : LegOff.bankruptMark.toNat < 104 := (by decide); omega)).trans hF.notBankrupt
      entryKEq := by dsimp only; rw [hSide, hU64 lp LegOff.entryK hLpHi (by have : LegOff.entryK.toNat + 8 ≤ 104 := (by decide); omega), hU64 (AccountView.dataPtr mkt) _ (by omega) (by omega)]; exact hF.entryKEq
      postOracOk := by rw [hU64 (AccountView.dataPtr mkt) MktOff.lastOracleSlot (by omega) (by have : MktOff.lastOracleSlot.toNat + 8 ≤ 400 := (by decide); omega), hU8 lp LegOff.postOracle hLpHi (by have : LegOff.postOracle.toNat < 104 := (by decide); omega)]; exact hF.postOracOk
      effRawNoOv := by dsimp only; rw [hSide, hRawB, hAdlS]; exact hF.effRawNoOv
      marginNoOv1 := by dsimp only; rw [hSide, hRawB, hAdlS, hMarkP]; exact hF.marginNoOv1
      marginNoOv2 := by dsimp only; rw [hSide, hRawB, hAdlS, hMarkP, hMmBps]; exact hF.marginNoOv2
      cachedMmMatch := by dsimp only; rw [hSide, hRawB, hAdlS, hMarkP, hMmBps, hMinMm, hU64 lp LegOff.cachedMm hLpHi (by have : LegOff.cachedMm.toNat + 8 ≤ 104 := (by decide); omega)]; exact hF.cachedMmMatch }

private theorem legPtrAt_toNat_le (fData : Ptr) (idx : Nat) (hFNW : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64) (hidx : idx < 8) :
    (Program.legPtrAt fData (UInt64.ofNat idx)).toNat = fData.toNat + 144 + idx * 104 := by
  unfold Program.legPtrAt
  have hPS : PflOff.size.toNat = 976 := rfl; have hHS : PflOff.headerSize.toNat = 144 := rfl; have hLS : PflOff.legStride.toNat = 104 := rfl
  have hIdx : (UInt64.ofNat idx).toNat = idx := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hMul : (UInt64.ofNat idx * PflOff.legStride).toNat = idx * 104 := by rw [UInt64.toNat_mul, hIdx, hLS, Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), hHS, hMul]; omega), u64_add_toNat_noWrap (by omega), hHS, hMul]

private theorem activeLegsFresh_of_memEqHi {s1 s2 : SvmState} {fData progId : Ptr} {curSlot : UInt64} {trailAccs : List AccountView}
    (hAF : ActiveLegsFresh s1 fData progId curSlot trailAccs)
    (hFHi : STACK_MEM_HI.toNat ≤ fData.toNat) (hFNW : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hPidHi : STACK_MEM_HI.toNat ≤ progId.toNat) (hPidNW : progId.toNat + 32 ≤ 2 ^ 64)
    (hTrailHi : ∀ m ∈ trailAccs, STACK_MEM_HI.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s1.mem x) :
    ActiveLegsFresh s2 fData progId curSlot trailAccs := by
  intro idx hidx lp hAct hSide
  have hPS : PflOff.size.toNat = 976 := rfl; have hLS : PflOff.legStride.toNat = 104 := rfl
  have hLpN : lp.toNat = fData.toNat + 144 + idx * 104 := legPtrAt_toNat_le fData idx hFNW hidx
  have hU8 : ∀ off : UInt64, off.toNat < 104 → s2.mem (lp + off) = s1.mem (lp + off) := fun off ho => hEq (lp + off) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hU64 : ∀ off : UInt64, off.toNat + 8 ≤ 104 → s2.readU64 (lp + off) = s1.readU64 (lp + off) := fun off ho =>
    readU64_of_eqHi hEq (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  rw [hU8 LegOff.active (by decide)] at hAct; rw [hU8 LegOff.side (by decide)] at hSide
  obtain ⟨hRS, hBk, hLm, ⟨m0, hm0, hm0k⟩, hAll⟩ := hAF idx hidx hAct hSide
  have hMkEq : ∀ m ∈ trailAccs, accKey s2 m = accKey s1 m := fun m hm => by
    have hmB := hTrailHi m hm
    exact readPubkey_of_eqHi hEq (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hLpMk : readPubkey s2 (lp + LegOff.market) = readPubkey s1 (lp + LegOff.market) := by
    have : LegOff.market.toNat + 32 ≤ 104 := by decide
    exact readPubkey_of_eqHi hEq (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  refine ⟨(hU64 LegOff.lastRefreshSlot (by decide)).trans hRS, (hU8 LegOff.bankruptMark (by decide)).trans hBk,
    by rw [hU64 LegOff.cachedMm (by decide), hU64 LegOff.lockedMm (by decide)]; exact hLm,
    ⟨m0, hm0, by rw [hMkEq m0 hm0, hLpMk]; exact hm0k⟩, fun m hm hmk => by
      rw [hMkEq m hm, hLpMk] at hmk; have hmB := hTrailHi m hm
      exact legFreshAgainstMkt_of_memEqHi (hAll m hm hmk) (by omega) (by omega) hmB.1 hmB.2 hPidHi hPidNW hEq⟩

private theorem checkAllLegsFreshLoop_succeeds
    (fData freshCtx progId trailStart : Ptr) (curSlot : UInt64) (trailAccs : List AccountView) (rem : Nat) (hRem : rem ≤ 8) :
    ∀ (s : SvmState),
      rem * 24 + 512 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ freshCtx.toNat → freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat →
      STACK_MEM_HI.toNat ≤ fData.toNat → fData.toNat + PflOff.size.toNat ≤ 2 ^ 64 →
      STACK_MEM_HI.toNat ≤ progId.toNat → progId.toNat + 32 ≤ 2 ^ 64 →
      trailAccs.length < 2 ^ 64 →
      (∀ m ∈ trailAccs, STACK_MEM_HI.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64) →
      s.readU64 (freshCtx + 0) = progId → s.readU64 (freshCtx + 8) = 0 → s.readU64 (freshCtx + 16) = 0 →
      s.readU64 (freshCtx + 24) = trailStart → s.readU64 (freshCtx + 32) = UInt64.ofNat trailAccs.length →
      TrailAccChain s trailStart trailAccs → ActiveLegsFresh s fData progId curSlot trailAccs →
      ∃ s', Program.checkAllLegsFreshLoop fData freshCtx curSlot (UInt64.ofNat (8 - rem)) true s = .ok () s' ∧
        512 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
        (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
        s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated := by
  induction rem with
  | zero =>
    intro s hSpLo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    unfold Program.checkAllLegsFreshLoop; have hGe : UInt64.ofNat (8 - 0) ≥ MAX_LEGS := by decide
    simp only [hGe, ↓reduceDIte, Pure.pure, SolanaM.pure]
    exact ⟨s, rfl, by omega, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl⟩
  | succ r ih =>
    intro s hSpLo hSpFc hFcHi hFHi hFNW hPidHi hPidNW hLenLt hTrailHi hFc0 hFc8 hFc16 hFc24 hFc32 hChain hAF
    have hIdxNat : (UInt64.ofNat (8 - (r + 1))).toNat = 7 - r := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    have hNotGe : ¬ (UInt64.ofNat (8 - (r + 1)) ≥ MAX_LEGS) := fun hge => by have := UInt64.le_iff_toNat_le.mp hge; have : MAX_LEGS.toNat = 8 := rfl; omega
    have hNextIdx : UInt64.ofNat (8 - (r + 1)) + 1 = UInt64.ofNat (8 - r) := UInt64.toNat_inj.mp (by
      have h1 : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by omega), hIdxNat, h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
    have hPS : PflOff.size.toNat = 976 := rfl; have hLS : PflOff.legStride.toNat = 104 := rfl
    have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
    have hIdxEq : UInt64.ofNat (7 - r) = UInt64.ofNat (8 - (r + 1)) := by congr 1; omega
    let lp := Program.legPtrAt fData (UInt64.ofNat (8 - (r + 1)))
    have hLpN : lp.toNat = fData.toNat + 144 + (7 - r) * 104 := by dsimp only [lp]; rw [← hIdxEq]; exact legPtrAt_toNat_le fData (7 - r) hFNW (by omega)
    have hFcNe0 : freshCtx ≠ 0 := fun hz => by have := congrArg UInt64.toNat hz; change freshCtx.toNat = 0 at this; omega
    by_cases hAct : s.readU8 (lp + LegOff.active) == 0
    · obtain ⟨s2, hRec, hS2Lo, hS2Hi, hS2Eq, hCpi2, hCid2, hAl2⟩ := ih (by omega) s (by omega) hSpFc hFcHi hFHi hFNW hPidHi hPidNW hLenLt hTrailHi hFc0 hFc8 hFc16 hFc24 hFc32 hChain hAF
      refine ⟨s2, ?_, hS2Lo, hS2Hi, hS2Eq, hCpi2, hCid2, hAl2⟩
      unfold Program.checkAllLegsFreshLoop; simp only [hNotGe, ↓reduceDIte]
      exact step_ld8 (by dsimp only [lp] at hAct; rw [beq_iff_eq.mp hAct]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hNextIdx]; exact hRec)
    · have hActNe : s.readU8 (lp + LegOff.active) ≠ 0 := fun h => hAct (beq_iff_eq.mpr h)
      by_cases hSide : s.readU8 (lp + LegOff.side) == SIDE_FLAT
      · obtain ⟨s2, hRec, hS2Lo, hS2Hi, hS2Eq, hCpi2, hCid2, hAl2⟩ := ih (by omega) s (by omega) hSpFc hFcHi hFHi hFNW hPidHi hPidNW hLenLt hTrailHi hFc0 hFc8 hFc16 hFc24 hFc32 hChain hAF
        refine ⟨s2, ?_, hS2Lo, hS2Hi, hS2Eq, hCpi2, hCid2, hAl2⟩
        unfold Program.checkAllLegsFreshLoop; simp only [hNotGe, ↓reduceDIte]
        exact step_ld8 (by dsimp only [lp] at hActNe hSide; simp only [bne_iff_ne.mpr hActNe, ↓reduceIte]; exact step_ld8 (by rw [beq_iff_eq.mp hSide]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hNextIdx]; exact hRec))
      · have hSideNe : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT := fun h => hSide (beq_iff_eq.mpr h)
        have hLeg := hAF (7 - r) (by omega); rw [hIdxEq] at hLeg
        obtain ⟨hRS, hBk, hLm, hExM, hAllM⟩ := hLeg hActNe hSideNe
        obtain ⟨mFound, hmMem, hmNe0, hmkEq, hFind⟩ := findMktInTrailLoop_succeeds s trailStart (lp + LegOff.market) trailAccs hChain hLenLt hExM
          (fun m hm hz => by have hmB := hTrailHi m hm; have := congrArg UInt64.toNat hz; change m.toNat = 0 at this; omega)
        have hTrailGt0 : UInt64.ofNat trailAccs.length > 0 := UInt64.lt_iff_toNat_lt.mpr (by
          have hPos : 0 < trailAccs.length := by cases trailAccs with | nil => cases hmMem | cons _ _ => exact Nat.succ_pos _
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt]; exact hPos)
        obtain ⟨s1, hVer, hS1Lo, hS1Hi, hS1Frame, hCpi1, hCid1, hAl1⟩ :=
          verifyLegFreshAgainstMkt_succeeds fData lp mFound progId curSlot s (by omega) (by omega) (by omega) (by omega) (hAllM mFound hmMem hmkEq)
        have hVerMkt : Program.verifyLegMktFresh fData lp freshCtx curSlot true s = .ok () s1 := by
          unfold Program.verifyLegMktFresh
          refine step_ld64 (step_ld64 (step_ld64 (step_ld64 (step_ld64 (by
            rw [hFc0, hFc8, hFc16, hFc24, hFc32]; simp only [show ¬ ((0 : UInt64) > 0) by decide, ↓reduceIte]
            exact step_ok ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) (by simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hTrailGt0]; exact step_ok hFind (step_req (bne_iff_ne.mpr hmNe0) hVer)))))))
        have hS1HiEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx => hS1Frame x (by omega)
        have hFcPres : ∀ off : UInt64, off.toNat + 8 ≤ 40 → s1.readU64 (freshCtx + off) = s.readU64 (freshCtx + off) := fun off ho =>
          readU64_of_eqHi hS1Frame (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        obtain ⟨s2, hRec, hS2Lo, hS2Hi, hS2Eq, hCpi2, hCid2, hAl2⟩ :=
          ih (by omega) s1 (by omega) (by omega) hFcHi hFHi hFNW hPidHi hPidNW hLenLt hTrailHi
            ((hFcPres 0 (by decide)).trans hFc0) ((hFcPres 8 (by decide)).trans hFc8)
            ((hFcPres 16 (by decide)).trans hFc16) ((hFcPres 24 (by decide)).trans hFc24)
            ((hFcPres 32 (by decide)).trans hFc32)
            (trailAccChain_of_memEqHi hChain (fun a ha => by have := hTrailHi a ha; have : MktOff.size.toNat = 400 := rfl; omega) hS1HiEq)
            (activeLegsFresh_of_memEqHi hAF hFHi hFNW hPidHi hPidNW hTrailHi hS1HiEq)
        refine ⟨s2, ?_, hS2Lo, by omega, fun x hx => (hS2Eq x hx).trans (hS1HiEq x hx), hCpi2.trans hCpi1, hCid2.trans hCid1, hAl2.trans hAl1⟩
        unfold Program.checkAllLegsFreshLoop; simp only [hNotGe, ↓reduceDIte]
        refine step_ld8 (by dsimp only [lp] at hActNe hSideNe; simp only [bne_iff_ne.mpr hActNe, ↓reduceIte]; exact step_ld8 (by
          simp only [bne_iff_ne.mpr hSideNe, ↓reduceIte]
          exact step_ld64 (step_req (by rw [hRS]; exact beq_self_eq_true _) (step_ld8 (step_ld64 (step_ld64 (step_req (by
            change (s.mem (lp + LegOff.bankruptMark) == 0 && decide (s.readU64 (lp + LegOff.lockedMm) ≥ s.readU64 (lp + LegOff.cachedMm))) = true
            rw [hBk, decide_eq_true (UInt64.le_iff_toNat_le.mpr hLm)]; rfl) (by simp only [bne_iff_ne.mpr hFcNe0, ↓reduceIte]; exact step_ok hVerMkt (by rw [hNextIdx]; exact hRec)))))))))

/-- Constructive liveness + metadata/stack frame for `Program.getClockSlot`. -/
private theorem program_getClockSlot_succeeds (s : SvmState)
    (hSpLo : 48 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ s', Program.getClockSlot s = .ok s.slot s' ∧
      s'.stackSp = s.stackSp - 40 ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have hNe0 : s.stackSp - 40 ≠ 0 := fun hz => by have := congrArg UInt64.toNat hz; change (s.stackSp - 40).toNat = 0 at this; omega
  obtain ⟨s', hLean, hSp', _⟩ := getClockSlot_succeeds s (by omega) hNe0
  have hProg := (prog_getClockSlot_ok_iff_leanSVM s.slot s s').mpr hLean
  have hOut := (do_getSlot_ok (by omega) hSpHi hLean).2.2.2.1
  have hMeta : s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated := by
    unfold LeanSVM.getClockSlot LeanSVM.getClock at hLean
    rcases (do_bind_ok_iff ..).mp hLean with ⟨buf, s1, h1, k1⟩; rcases (stackAlloc_ok_iff ..).mp h1 with ⟨rfl, rfl⟩
    rcases (do_bind_ok_iff ..).mp k1 with ⟨_, s2, h2, k2⟩; rcases (do_require_bind_ok ..).mp k2 with ⟨_, k3⟩
    rcases do_rawReadU64_ok k3 with ⟨_, rfl⟩
    have hAl : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
    rw [hAl] at h2; unfold sysGetClock at h2; simp only [beq_false_of_ne hNe0, Bool.false_eq_true, ↓reduceIte] at h2
    cases h2; exact ⟨rfl, rfl, rfl⟩
  exact ⟨s', hProg, hSp', hMeta.1, hMeta.2.1, hMeta.2.2, fun x hx => hOut x (by omega)⟩

/-- **P7 Handler-Level Liveness for Active `0..8`-Leg Portfolios (`op7_withdraw_succeeds_active`)**. -/
theorem op7_withdraw_succeeds_active
    {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    {trailAccs : List AccountView} {trailStart : Ptr} {s : SvmState}
    (hParse      : parseStrict7 input PErr.aliasedAccounts s =
                     .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId) s)
    (hCpi        : s.cpiHandler = defaultCpiHandler)
    (hSpLo       : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc    : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hInputHi    : STACK_MEM_HI.toNat ≤ input.toNat) (hInputNW : input.toNat + 8 ≤ 2 ^ 64)
    (hPidHi      : STACK_MEM_HI.toNat ≤ progId.toNat) (hPidNW : progId.toNat + 32 ≤ 2 ^ 64)
    (hDexHi      : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64)
    (hPflHi      : STACK_MEM_HI.toNat ≤ pfl.toNat) (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64)
    (hTokHi      : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi    : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi     : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi     : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP     : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV     : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM     : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD     : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT     : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV     : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM     : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD     : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT     : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD     : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen      : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig   : s.mem (owner + ABI.accIsSignerOffset) ≠ 0)
    (hDexWr      : s.mem (dex + ABI.accIsWritableOffset) ≠ 0) (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hVaultWr    : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0) (hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn     : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMagic   : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn     : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMagic   : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex     : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner   : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND      : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker) (hVaultND : s.mem vaultPda = ABI.nonDupMarker)
    (hTokId      : accKey s tokProg = splTokenProgId)
    (hDexMint    : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault   : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV    : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hNAccs      : s.readU64 input = UInt64.ofNat (7 + trailAccs.length)) (hTrailLen : 7 + trailAccs.length < 2 ^ 64)
    (hTrailStart : trailAccs.length > 0 → AccountView.nextCursor tokProg s = .ok trailStart s)
    (hTrailHi    : ∀ m ∈ trailAccs, STACK_MEM_HI.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64)
    (hTrailChain : TrailAccChain s trailStart trailAccs)
    (hLegsFresh  : ActiveLegsFresh s (AccountView.dataPtr pfl) progId s.slot trailAccs)
    (hCapGe      : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot    : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk       : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
                     ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe   : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn   : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId) (hDestOwn : accOwner s destTok = splTokenProgId)
    (hVaultSz    : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165) (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz     : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintInit   : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec    : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt    : s.mem (AccountView.dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint  : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint) (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN    : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0) (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultAuth  : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal     : amount.toNat ≤ (splBalance s vaultPda).toNat) (hSplNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda        : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex)
                     (s.mem (AccountView.dataPtr dex + DexOff.vaultBump))) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s',
      Program.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hDexSzN : DexOff.size.toNat = 128 := rfl; have hPflSzN : PflOff.size.toNat = 976 := rfl
  have hDDataN := dataPtr_toNat_of_lt (a := dex) (by omega); have hFDataN := dataPtr_toNat_of_lt (a := pfl) (by omega)
  have hVDataN := dataPtr_toNat_of_lt (a := vaultPda) (by omega); have hMDataN := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hTDataN := dataPtr_toNat_of_lt (a := destTok) (by omega)
  -- Step A: Clock slot + `freshCtx` + `checkAllLegsFreshLoop`:
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkHi⟩ := program_getClockSlot_succeeds s (by omega) hSpHi
  have hClkSpN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hClkSp, u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  have hNAccsClk : sClk.readU64 input = UInt64.ofNat (7 + trailAccs.length) := (readU64_of_eqHi hClkHi hInputHi hInputNW).trans hNAccs
  have hTrailCntEq : (if UInt64.ofNat (7 + trailAccs.length) > 7 then UInt64.ofNat (7 + trailAccs.length) - 7 else 0) = UInt64.ofNat trailAccs.length := by
    have h7 : (7 : UInt64).toNat = 7 := rfl; have hN : (UInt64.ofNat (7 + trailAccs.length)).toNat = 7 + trailAccs.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hTrailLen]
    by_cases ht : trailAccs.length = 0
    · rw [show UInt64.ofNat (7 + trailAccs.length) = 7 by rw [ht]; rfl, ht]; decide
    · have hGt : UInt64.ofNat (7 + trailAccs.length) > 7 := UInt64.lt_iff_toNat_lt.mpr (by omega)
      simp only [hGt, ↓reduceIte]; apply UInt64.toNat_inj.mp
      rw [u64_sub_toNat_noWrap (by omega), hN, h7, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  let trailEff : Ptr := if trailAccs.length > 0 then trailStart else 0
  let freshCtx : Ptr := sClk.stackSp - 40
  have hFcNat : freshCtx.toNat = s.stackSp.toNat - 80 := by change (sClk.stackSp - 40).toNat = _; rw [u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega), hClkSpN]; rfl
  let sFc0 : SvmState := { sClk with stackSp := freshCtx }
  let sFc1 := sFc0.writeU64 (freshCtx + 0) progId; let sFc2 := sFc1.writeU64 (freshCtx + 8) 0
  let sFc3 := sFc2.writeU64 (freshCtx + 16) 0; let sFc4 := sFc3.writeU64 (freshCtx + 24) trailEff
  let sFc5 := sFc4.writeU64 (freshCtx + 32) (UInt64.ofNat trailAccs.length)
  have hFcOff : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 40 → (freshCtx + c).toNat = freshCtx.toNat + n := fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hFcHiEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sFc5.mem x = s.mem x := fun x hx => by
    have hOut : ∀ (c : UInt64) (n : Nat), c.toNat = n → n + 8 ≤ 40 → ¬ inSpan (freshCtx + c) 8 x := fun c n hc hn hin => by
      have := hin.2; rw [hFcOff c n hc (by omega)] at this; have : (8 : UInt64).toNat = 8 := rfl; omega
    dsimp only [sFc5, sFc4, sFc3, sFc2, sFc1, sFc0]
    rw [mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 32 32 rfl (by decide)]; omega) (hOut 32 32 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 24 24 rfl (by decide)]; omega) (hOut 24 24 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 16 16 rfl (by decide)]; omega) (hOut 16 16 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 8  8  rfl (by decide)]; omega) (hOut 8  8  rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 0  0  rfl (by decide)]; omega) (hOut 0  0  rfl (by decide))]
    exact hClkHi x hx
  have hFcDisj : ∀ (c : UInt64) (n : Nat) (d : UInt64) (m : Nat), c.toNat = n → d.toNat = m → n + 8 ≤ m → m + 8 ≤ 40 →
      ∀ x, inSpan (freshCtx + c) 8 x → ¬ inSpan (freshCtx + d) 8 x := fun c n d m hc hd hle hm x hx =>
    inSpan_disjoint_right (by rw [hFcOff c n hc (by omega), hFcOff d m hd (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega) hx
  have hFcR0 : sFc5.readU64 (freshCtx + 0) = progId := (readU64_eq_of_memEqRange (by rw [hFcOff 0 0 rfl (by decide)]; omega) fun x hx => by
    dsimp only [sFc5, sFc4, sFc3, sFc2]
    rw [mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 32 32 rfl (by decide)]; omega) (hFcDisj 0 0 32 32 rfl rfl (by decide) (by decide) x hx),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 24 24 rfl (by decide)]; omega) (hFcDisj 0 0 24 24 rfl rfl (by decide) (by decide) x hx),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 16 16 rfl (by decide)]; omega) (hFcDisj 0 0 16 16 rfl rfl (by decide) (by decide) x hx),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 8  8  rfl (by decide)]; omega) (hFcDisj 0 0 8  8  rfl rfl (by decide) (by decide) x hx)]).trans (SvmState.readU64_writeU64_same _ _ _)
  have hFcR8 : sFc5.readU64 (freshCtx + 8) = 0 := (readU64_eq_of_memEqRange (by rw [hFcOff 8 8 rfl (by decide)]; omega) fun x hx => by
    dsimp only [sFc5, sFc4, sFc3]
    rw [mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 32 32 rfl (by decide)]; omega) (hFcDisj 8 8 32 32 rfl rfl (by decide) (by decide) x hx),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 24 24 rfl (by decide)]; omega) (hFcDisj 8 8 24 24 rfl rfl (by decide) (by decide) x hx),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 16 16 rfl (by decide)]; omega) (hFcDisj 8 8 16 16 rfl rfl (by decide) (by decide) x hx)]).trans (SvmState.readU64_writeU64_same _ _ _)
  have hFcR16 : sFc5.readU64 (freshCtx + 16) = 0 := (readU64_eq_of_memEqRange (by rw [hFcOff 16 16 rfl (by decide)]; omega) fun x hx => by
    dsimp only [sFc5, sFc4]
    rw [mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 32 32 rfl (by decide)]; omega) (hFcDisj 16 16 32 32 rfl rfl (by decide) (by decide) x hx),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 24 24 rfl (by decide)]; omega) (hFcDisj 16 16 24 24 rfl rfl (by decide) (by decide) x hx)]).trans (SvmState.readU64_writeU64_same _ _ _)
  have hFcR24 : sFc5.readU64 (freshCtx + 24) = trailEff := (readU64_eq_of_memEqRange (by rw [hFcOff 24 24 rfl (by decide)]; omega) fun x hx =>
    mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 32 32 rfl (by decide)]; omega) (hFcDisj 24 24 32 32 rfl rfl (by decide) (by decide) x hx)).trans (SvmState.readU64_writeU64_same _ _ _)
  have hChainFc : TrailAccChain sFc5 trailEff trailAccs := by
    by_cases ht : trailAccs.length > 0
    · simp only [ht, ↓reduceIte, trailEff]
      exact trailAccChain_of_memEqHi hTrailChain (fun a ha => by have := hTrailHi a ha; have : MktOff.size.toNat = 400 := rfl; omega) hFcHiEq
    · cases trailAccs with | nil => exact .nil _ | cons _ _ => simp at ht
  obtain ⟨sFresh, hFreshOk, hFreshSpLo, hFreshSpHi, hFreshHiEq, hFreshCpi, hFreshCid, hFreshAl⟩ :=
    checkAllLegsFreshLoop_succeeds (AccountView.dataPtr pfl) freshCtx progId trailEff s.slot trailAccs 8 (Nat.le_refl _)
      sFc5 (by change 8 * 24 + 512 ≤ freshCtx.toNat; omega) (Nat.le_refl _) (by omega) (by omega) (by omega)
      hPidHi hPidNW (by omega) hTrailHi hFcR0 hFcR8 hFcR16 hFcR24 (SvmState.readU64_writeU64_same _ _ _) hChainFc
      (activeLegsFresh_of_memEqHi hLegsFresh (by omega) (by omega) hPidHi hPidNW hTrailHi hFcHiEq)
  have hFreshEqS : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sFresh.mem x = s.mem x := fun x hx => (hFreshHiEq x hx).trans (hFcHiEq x hx)
  -- Step B: Portfolio & DEX accounting writes:
  let freeCap := s.readU64 (AccountView.dataPtr pfl + PflOff.capital); let remFree := freeCap - amount
  let lockedMm := s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm); let totIm := s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)
  let totCapDex := s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital); let vBalDex := s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)
  have hRdF : ∀ b off : UInt64, STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + off.toNat + 8 ≤ 2 ^ 64 → sFresh.readU64 (b + off) = s.readU64 (b + off) :=
    fun b off hb hnw => readU64_of_eqHi hFreshEqS (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hRemNat : remFree.toNat = freeCap.toNat - amount.toNat := u64_sub_toNat_noWrap hCapGe
  have hTotGeIm : remFree + lockedMm ≥ totIm := UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap (by rw [hRemNat]; exact hNoOvTot), hRemNat]; exact hImOk)
  let sW1 := sFresh.writeU64 (AccountView.dataPtr pfl + PflOff.capital) remFree
  let sW2 := sW1.writeU64 (AccountView.dataPtr dex + DexOff.totalCapital) (totCapDex - amount)
  let sW3 := sW2.writeU64 (AccountView.dataPtr dex + DexOff.vaultBalance) (vBalDex - amount)
  have hPflCapN : (AccountView.dataPtr pfl + PflOff.capital).toNat = pfl.toNat + 176 := by have : PflOff.capital.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by omega), hFDataN, this]
  have hDexTCN : (AccountView.dataPtr dex + DexOff.totalCapital).toNat = dex.toNat + 184 := by have : DexOff.totalCapital.toNat = 96 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
  have hDexVBN : (AccountView.dataPtr dex + DexOff.vaultBalance).toNat = dex.toNat + 176 := by have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
  have hW3Out : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x → ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
      sW3.mem x = s.mem x := fun x hx hnp hnt hnv => by
    dsimp only [sW3, sW2, sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) hnv, mem_writeU64_outside_span _ _ _ _ (by omega) hnt, mem_writeU64_outside_span _ _ _ _ (by omega) hnp]; exact hFreshEqS x hx
  have hDsz : (88 + DexOff.size).toNat = 216 := (by decide)
  have hPsz : (88 + PflOff.size).toNat = 1064 := (by decide)
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have hDexNotPflCap : ∀ x, inSpan dex (88 + DexOff.size) x → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x := fun x hx hin => by
    have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjDP with h | h <;> omega
  have hSubTC : Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital amount sW1 = .ok () sW2 := by
    rw [prog_subU64At_ok_iff]
    have hEq : sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = totCapDex := readU64_eq_of_memEqRange (by omega) fun x hx => by
      dsimp only [sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]; exact hFreshEqS x (by have := hx.1; omega)
    rw [hEq]; exact ⟨hTotCapGe, rfl⟩
  have hSubVB : Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount sW2 = .ok () sW3 := by
    rw [prog_subU64At_ok_iff]
    have hEq : sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = vBalDex := readU64_eq_of_memEqRange (by omega) fun x hx => by
      dsimp only [sW2, sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) (inSpan_disjoint_right (by omega) hx),
        mem_writeU64_outside_span _ _ _ _ (by omega) (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]; exact hFreshEqS x (by have := hx.1; omega)
    rw [hEq]; exact ⟨hVaultBalGe, rfl⟩
  have hW3EqAcc : ∀ (a : AccountView) (sz : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      ∀ x, inSpan a sz x → sW3.mem x = s.mem x := fun a sz ha hd hp x hx =>
    hW3Out x (by have := hx.1; omega) (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hp with h | h <;> omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hd with h | h <;> omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hd with h | h <;> omega)
  have hW3AccU8 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat < a.toNat + sz.toNat → sW3.mem p = s.mem p := fun a sz p ha hd hp h1 h2 => hW3EqAcc a sz ha hd hp p ⟨h1, h2⟩
  have hW3AccU32 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 4 ≤ a.toNat + sz.toNat → p.toNat + 4 ≤ 2 ^ 64 → sW3.readU32 p = s.readU32 p := fun a sz p ha hd hp h1 h2 hnw =>
    readU32_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩
  have hW3AccU64 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 8 ≤ a.toNat + sz.toNat → p.toNat + 8 ≤ 2 ^ 64 → sW3.readU64 p = s.readU64 p := fun a sz p ha hd hp h1 h2 hnw =>
    readU64_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; omega⟩
  have hW3AccPk : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 32 ≤ a.toNat + sz.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sW3 p = readPubkey s p := fun a sz p ha hd hp h1 h2 hnw =>
    readPubkey_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩
  have h253 : ((88 : UInt64) + 165).toNat = 253 := (by decide)
  have h170 : ((88 : UInt64) + 82).toNat = 170 := (by decide)
  have c88 : (88 : UInt64).toNat = 88 := rfl
  have hW3DexKey : accKey sW3 dex = accKey s dex := by
    have hK := keyPtr_toNat_of_lt (a := dex) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hW3Out x (by have := hx.1; omega)
      (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩)
      (inSpan_disjoint_right (by have : (32 : UInt64).toNat = 32 := rfl; omega) hx)
      (inSpan_disjoint_right (by have : (32 : UInt64).toNat = 32 := rfl; omega) hx)
  have hW3TokKey   : accKey sW3 tokProg  = accKey s tokProg  := hW3AccPk tokProg  88         _ hTokHi   hDisjDT hDisjPT (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3VaultKey : accKey sW3 vaultPda = accKey s vaultPda := hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3MintKey  : accKey sW3 mint     = accKey s mint     := hW3AccPk mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3DestKey  : accKey sW3 destTok  = accKey s destTok  := hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3VaultBal : splBalance sW3 vaultPda = splBalance s vaultPda := hW3AccU64 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
  have hW3DestBal  : splBalance sW3 destTok  = splBalance s destTok  := hW3AccU64 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
  have hW3Cpi : sW3.cpiHandler = defaultCpiHandler := hFreshCpi.trans (hClkCpi.trans hCpi)
  have hW3Cid : sW3.callerProgramId = s.callerProgramId := hFreshCid.trans hClkCid
  have hW3Al  : sW3.txDataAllocated = s.txDataAllocated := hFreshAl.trans hClkAl
  -- Step C: Execute constructive SPL `tokenTransferCheckedSigned_succeeds`!
  obtain ⟨sCpi, hCpiRun, hCpiVBal, hCpiDBal, hCpiFrame⟩ :=
    tokenTransferCheckedSigned_succeeds (tokProg := tokProg) (vaultPda := vaultPda) (mint := mint) (destTok := destTok) (dex := dex)
      (amount := amount) (dec := s.mem (AccountView.dataPtr dex + DexOff.decimals))
      (bump := s.mem (AccountView.dataPtr dex + DexOff.vaultBump)) (tagU32 := TAG_DEX_VAULT) (s := sW3)
      hW3Cpi hFreshSpLo (by have : sFc5.stackSp.toNat = freshCtx.toNat := rfl; change sFresh.stackSp.toNat ≤ _; omega) (by rw [hW3Al]; exact hTxAlloc) (by rw [hW3Cid]; exact hCallerL)
      hDexHi (by omega) hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW
      (by rw [hW3AccU8 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; exact hVaultWr)
      (by rw [hW3AccU8 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; exact hDestWr)
      (hW3TokKey.trans hTokId)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hVaultOwn)
      ((hW3AccPk mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hMintOwn)
      ((hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hDestOwn)
      ((hW3AccU64 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hVaultSz)
      ((hW3AccU64 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hMintSz)
      ((hW3AccU64 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hDestSz)
      ((hW3AccU8 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : (45 : UInt64).toNat = 45 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (45 : UInt64).toNat = 45 := rfl; omega)]; have : (45 : UInt64).toNat = 45 := rfl; omega)).trans hMintInit)
      ((hW3AccU8 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : (44 : UInt64).toNat = 44 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (44 : UInt64).toNat = 44 := rfl; omega)]; have : (44 : UInt64).toNat = 44 := rfl; omega)).trans hMintDec)
      ((hW3AccU8 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; have : (108 : UInt64).toNat = 108 := rfl; omega)).trans hVaultSt)
      ((hW3AccU8 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; have : (108 : UInt64).toNat = 108 := rfl; omega)).trans hDestSt)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by omega) (by omega) (by omega)).trans (hVaultMint.trans hW3MintKey.symm))
      ((hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by omega) (by omega) (by omega)).trans (hDestMint.trans hW3MintKey.symm))
      ((hW3AccU32 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega)).trans hVaultNN)
      ((hW3AccU32 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega)).trans hDestNN)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega)).trans (hVaultAuth.trans hW3VaultKey.symm))
      (by rw [hW3VaultKey, hW3DestKey]; exact fun h => hDestNeV h.symm)
      (by rw [hW3MintKey, hW3DestKey]; exact hMintNeD)
      hDisjVD (by rw [hW3VaultBal]; exact hSplBal) (by rw [hW3DestBal]; exact hSplNoOv)
      (by rw [hW3DexKey, hW3VaultKey, hW3Cid]; exact hPda)
      (by rw [hW3VaultKey]; exact hPdaOffCurve)
  let sFinal : SvmState := { sCpi with logs := sCpi.logs ++ [s!"{EvtTag.withdraw} {sCpi.readU64 (AccountView.dataPtr pfl + PflOff.portfolioId)} {amount} {remFree} {(0 : UInt64)}"] }
  have hNotSpl : ∀ (a : AccountView) (sz : UInt64), spansDisjoint a sz vaultPda (88 + 165) → spansDisjoint a sz destTok (88 + 165) →
      ∀ x, inSpan a sz x → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x ∧ ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x := fun a sz hv hd x hx => by
    have h64V : (AccountView.dataPtr vaultPda + 64).toNat = vaultPda.toNat + 152 := by have : (64 : UInt64).toNat = 64 := rfl; rw [u64_add_toNat_noWrap (by omega), hVDataN, this]
    have h64D : (AccountView.dataPtr destTok + 64).toNat = destTok.toNat + 152 := by have : (64 : UInt64).toNat = 64 := rfl; rw [u64_add_toNat_noWrap (by omega), hTDataN, this]
    have hx1 := hx.1; have hx2 := hx.2
    exact ⟨fun hin => by have := hin.1; have := hin.2; rcases hv with h | h <;> omega,
           fun hin => by have := hin.1; have := hin.2; rcases hd with h | h <;> omega⟩
  have hDecEq : sW3.mem (AccountView.dataPtr dex + DexOff.decimals) = s.mem (AccountView.dataPtr dex + DexOff.decimals) := by
    have ha : (AccountView.dataPtr dex + DexOff.decimals).toNat = dex.toNat + 94 := by have : DexOff.decimals.toNat = 6 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
    exact hW3Out _ (by omega) (hDexNotPflCap _ ⟨by omega, by omega⟩) (fun hin => by have := hin.1; omega) (fun hin => by have := hin.1; omega)
  have hBumpEq : sW3.mem (AccountView.dataPtr dex + DexOff.vaultBump) = s.mem (AccountView.dataPtr dex + DexOff.vaultBump) := by
    have ha : (AccountView.dataPtr dex + DexOff.vaultBump).toNat = dex.toNat + 93 := by have : DexOff.vaultBump.toNat = 5 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
    exact hW3Out _ (by omega) (hDexNotPflCap _ ⟨by omega, by omega⟩) (fun hin => by have := hin.1; omega) (fun hin => by have := hin.1; omega)
  refine ⟨sFinal, ?_,
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl pfl (88 + PflOff.size) hDisjPV hDisjPD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans
      ((readU64_eq_of_memEqRange (by omega) fun x hx => by
        dsimp only [sW3, sW2]; have hND : ∀ q : Ptr, dex.toNat ≤ q.toNat → q.toNat + 8 ≤ dex.toNat + 216 → ¬ inSpan q 8 x := fun _ hq1 hq2 hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjDP with h | h <;> omega
        rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hND _ (by omega) (by omega)), mem_writeU64_outside_span _ _ _ _ (by omega) (hND _ (by omega) (by omega))]).trans (SvmState.readU64_writeU64_same _ _ _)),
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl dex (88 + DexOff.size) hDisjDV hDisjDD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans
      ((readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span _ _ _ _ (by omega) (inSpan_disjoint_left (by omega) hx)).trans (SvmState.readU64_writeU64_same _ _ _)),
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl dex (88 + DexOff.size) hDisjDV hDisjDD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans (SvmState.readU64_writeU64_same _ _ _),
    by change splBalance sCpi vaultPda = _; rw [hCpiVBal, hW3VaultBal],
    by change splBalance sCpi destTok = _; rw [hCpiDBal, hW3DestBal],
    fun x hx hnp hnt hnv hnvb hndb => (hCpiFrame x hx hnvb hndb).trans (hW3Out x hx hnp hnt hnv)⟩
  unfold Program.handleWithdrawCollateral
  refine step_ok hParse (step_req (by simp [hIxLen]) (step_ok ((prog_requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩) ?_))
  refine step_ok ((prog_requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) (step_ok ((prog_requireWritable_ok_iff ..).mpr ⟨hPflWr, rfl⟩) ?_)
  refine step_ok ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hDexOwn, hDexLen, by simpa [DexOff.magic, u64_add_0] using hDexMagic, rfl⟩) ?_
  refine step_ok ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hPflOwn, hPflLen, by simpa [PflOff.magic, u64_add_0] using hPflMagic, rfl⟩) ?_
  refine step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) (step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hPflOwner, rfl⟩) ?_)
  refine step_ok ((prog_checkDexVaultAndMint_ok_iff ..).mpr ⟨hTokND, hMintND, hVaultND, hTokId, hDexMint, hDexVault, rfl⟩) ?_
  refine step_ok ((prog_requireKeyNe_ok_iff ..).mpr ⟨hDestNeV, rfl⟩) (step_ld64 ?_)
  rw [hAmtLoad]
  refine step_req (by simp [hAmtPos]) (step_ok hClkOk (step_ok ((rawLoadU64_ok_iff ..).mpr ⟨hNAccsClk.symm, rfl⟩) ?_))
  dsimp only; rw [hTrailCntEq]
  have hCont : ∀ tPtr : Ptr, tPtr = trailEff →
      (do let freshCtx ← stackAlloc 40; storeU64 freshCtx 0 progId; storeU64 freshCtx 8 0; storeU64 freshCtx 16 0
          storeU64 freshCtx 24 tPtr; storeU64 freshCtx 32 (UInt64.ofNat trailAccs.length)
          Program.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx s.slot 0 true
          let freeCap ← loadU64 (AccountView.dataPtr pfl) PflOff.capital
          let remFree ← checkedSub64 freeCap amount PErr.insufficientFunds
          let totCap ← checkedAdd64 remFree (← loadU64 (AccountView.dataPtr pfl) PflOff.totalLockedMm)
          SolanaM.require (totCap >= (← loadU64 (AccountView.dataPtr pfl) PflOff.totalIm)) PErr.insufficientMargin
          storeU64 (AccountView.dataPtr pfl) PflOff.capital remFree
          Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital amount
          Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount
          let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
          log64 EvtTag.withdraw (← loadU64 (AccountView.dataPtr pfl) PflOff.portfolioId) amount remFree 0) sClk = .ok () sFinal := by
    intro tPtr ht; subst ht
    refine step_ok ((stackAlloc_ok_iff 40 freshCtx sClk sFc0).mpr ⟨rfl, rfl⟩) ?_
    refine step_st64 (step_st64 (step_st64 (step_st64 (step_st64 (step_ok hFreshOk (step_ld64 ?_))))))
    rw [hRdF _ _ (by omega) (by have : PflOff.capital.toNat = 88 := rfl; omega)]
    refine step_ok ((checkedSub64_ok_iff ..).mpr ⟨hCapGe, rfl, hRemNat, rfl⟩) (step_ld64 ?_)
    rw [hRdF _ _ (by omega) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)]
    refine step_ok ((checkedAdd64_ok_iff ..).mpr ⟨by rw [hRemNat]; exact hNoOvTot, rfl, u64_add_toNat_noWrap (by rw [hRemNat]; exact hNoOvTot), rfl⟩) (step_ld64 ?_)
    rw [hRdF _ _ (by omega) (by have : PflOff.totalIm.toNat = 104 := rfl; omega)]
    refine step_req (by change decide (remFree + lockedMm ≥ totIm) = true; simp [hTotGeIm]) ?_
    refine step_st64 (step_ok hSubTC (step_ok hSubVB (step_ld8 (step_ld8 ?_))))
    change (CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount (sW3.mem _) TAG_DEX_VAULT (AccountView.keyPtr dex) (sW3.mem _) >>= _) sW3 = _
    rw [hDecEq, hBumpEq]; exact step_ok hCpiRun (step_ld64 rfl)
  by_cases ht : trailAccs.length > 0
  · have hGt : UInt64.ofNat trailAccs.length > 0 := UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact ht)
    simp only [hGt, ↓reduceIte]
    have hNextClk : AccountView.nextCursor tokProg sClk = .ok trailStart sClk := by
      have hNextS := hTrailStart ht; rw [nextCursor_ok_iff] at hNextS ⊢
      have c80 : ABI.accDataLenOffset.toNat = 80 := rfl
      exact ⟨rfl, by rw [show sClk.readU8 tokProg = s.readU8 tokProg from hClkHi tokProg hTokHi,
        readU64_of_eqHi hClkHi (by rw [u64_add_toNat_noWrap (by omega), c80]; omega) (by rw [u64_add_toNat_noWrap (by omega), c80]; omega)]; exact hNextS.2⟩
    exact step_ok hNextClk (hCont trailStart (by simp [trailEff, ht]))
  · have h0 : trailAccs.length = 0 := by omega
    simp only [show ¬ (UInt64.ofNat trailAccs.length > 0) by rw [h0]; decide, ↓reduceIte]
    exact step_ok ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) (hCont 0 (by simp [trailEff, ht]))

/-- **P7 Handler-Level Liveness on Flat Portfolios (`op7_withdraw_succeeds_on_flat`)**. -/
theorem op7_withdraw_succeeds_on_flat
    {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64} {s : SvmState}
    (hParse      : parseStrict7 input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId) s)
    (hCpi        : s.cpiHandler = defaultCpiHandler)
    (hSpLo       : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc    : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hInputHi    : STACK_MEM_HI.toNat ≤ input.toNat) (hInputNW : input.toNat + 8 ≤ 2 ^ 64)
    (hPidHi      : STACK_MEM_HI.toNat ≤ progId.toNat) (hPidNW : progId.toNat + 32 ≤ 2 ^ 64)
    (hDexHi      : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64)
    (hPflHi      : STACK_MEM_HI.toNat ≤ pfl.toNat) (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64)
    (hTokHi      : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi    : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi     : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi     : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP     : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV     : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM     : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD     : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT     : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV     : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM     : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD     : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT     : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD     : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen      : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig   : s.mem (owner + ABI.accIsSignerOffset) ≠ 0)
    (hDexWr      : s.mem (dex + ABI.accIsWritableOffset) ≠ 0) (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hVaultWr    : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0) (hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn     : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMagic   : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn     : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMagic   : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex     : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner   : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND      : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker) (hVaultND : s.mem vaultPda = ABI.nonDupMarker)
    (hTokId      : accKey s tokProg = splTokenProgId)
    (hDexMint    : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault   : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV    : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hNAccs      : s.readU64 input = 7)
    (hFlat       : ∀ idx : Nat, idx < 8 → let lp := Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat idx); s.mem (lp + LegOff.active) = 0 ∨ s.mem (lp + LegOff.side) = SIDE_FLAT)
    (hCapGe      : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot    : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) + (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk       : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤ ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) + (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe   : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn   : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId) (hDestOwn : accOwner s destTok = splTokenProgId)
    (hVaultSz    : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165) (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz     : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintInit   : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec    : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt    : s.mem (AccountView.dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint  : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint) (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN    : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0) (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultAuth  : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal     : amount.toNat ≤ (splBalance s vaultPda).toNat) (hSplNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda        : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump))) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s',
      Program.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount := by
  obtain ⟨s', hOk, hC, hTC, hVB, hSV, hSD, _⟩ := op7_withdraw_succeeds_active (trailAccs := []) (trailStart := 0)
    hParse hCpi hSpLo hSpHi hTxAlloc hCallerL hInputHi hInputNW hPidHi hPidNW
    hDexHi hDexNW hPflHi hPflNW hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW
    hDisjDP hDisjDV hDisjDM hDisjDD hDisjDT hDisjPV hDisjPM hDisjPD hDisjPT hDisjVD
    hIxLen hAmtLoad hAmtPos hOwnerSig hDexWr hPflWr hVaultWr hDestWr
    hDexOwn hDexLen hDexMagic hPflOwn hPflLen hPflMagic hPflDex hPflOwner
    hTokND hMintND hVaultND hTokId hDexMint hDexVault hDestNeV hMintNeD
    hNAccs (by decide) (fun h => absurd h (by decide)) (fun _ h => nomatch h) (.nil 0)
    (fun idx hidx hAct hSide => (hFlat idx hidx).elim (fun h => absurd h hAct) (fun h => absurd h hSide))
    hCapGe hNoOvTot hImOk hTotCapGe hVaultBalGe hVaultOwn hMintOwn hDestOwn hVaultSz hMintSz hDestSz
    hMintInit hMintDec hVaultSt hDestSt hVaultMint hDestMint hVaultNN hDestNN hVaultAuth hSplBal hSplNoOv hPda hPdaOffCurve
  exact ⟨s', hOk, hC, hTC, hVB, hSV, hSD⟩

/-! ===========================================================================
    SECTION 4: P7 CHAIN-LEVEL WITHDRAWAL LIVENESS (`ChainLiveness` + `SanitizedTx`)
    =========================================================================== -/

/-- Portfolio free capital stored in `Chain` state `c` at `pKey`. -/
def chainPflCapital (c : Chain) (pKey : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty pKey).data PflOff.capital.toNat

/-- Concrete 9-byte `Op 7 WithdrawCollateral` instruction payload `[7, amount_le64]`. -/
def withdrawIx (amount : UInt64) : ByteArray :=
  ByteArray.mk #[IxOp.withdrawCollateral,
    u64Byte amount 0, u64Byte amount 1, u64Byte amount 2, u64Byte amount 3,
    u64Byte amount 4, u64Byte amount 5, u64Byte amount 6, u64Byte amount 7]

/-- Concrete Agave account-meta list for `Op 7 WithdrawCollateral`:
    `[dex(w), pfl(w), owner(r), destTok(w), mint(r), vaultPda(w), splTokenProg(r)] ++ trailMkts(r)`. -/
def withdrawMetas (dexKey pKey u destTokKey mintKey vaultKey : Pubkey)
    (trailMktKeys : List Pubkey) : List TxAccMeta :=
  [ { key := dexKey,         isWritable := true  },
    { key := pKey,           isWritable := true  },
    { key := u,              isWritable := false },
    { key := destTokKey,     isWritable := true  },
    { key := mintKey,        isWritable := false },
    { key := vaultKey,       isWritable := true  },
    { key := splTokenProgId, isWritable := false } ] ++
  trailMktKeys.map (fun k => { key := k, isWritable := false })

private theorem withdrawIx_amount (amount : UInt64) : byteArrayReadU64 (withdrawIx amount) 1 = amount := by
  unfold byteArrayReadU64 byteArrayReadU32
  change (((u64Byte amount 0).toUInt32 ||| (u64Byte amount 1).toUInt32 <<< 8 |||
    (u64Byte amount 2).toUInt32 <<< 16 ||| (u64Byte amount 3).toUInt32 <<< 24).toUInt64 |||
    ((u64Byte amount 4).toUInt32 ||| (u64Byte amount 5).toUInt32 <<< 8 |||
    (u64Byte amount 6).toUInt32 <<< 16 ||| (u64Byte amount 7).toUInt32 <<< 24).toUInt64 <<< 32) = amount
  have hs : ∀ (v : UInt64),
      u64Byte v 0 = v.toUInt32.toUInt8 ∧ u64Byte v 1 = (v.toUInt32 >>> 8).toUInt8 ∧
      u64Byte v 2 = (v.toUInt32 >>> 16).toUInt8 ∧ u64Byte v 3 = (v.toUInt32 >>> 24).toUInt8 ∧
      u64Byte v 4 = (v >>> 32).toUInt32.toUInt8 ∧ u64Byte v 5 = ((v >>> 32).toUInt32 >>> 8).toUInt8 ∧
      u64Byte v 6 = ((v >>> 32).toUInt32 >>> 16).toUInt8 ∧ u64Byte v 7 = ((v >>> 32).toUInt32 >>> 24).toUInt8 := fun v => by
    unfold u64Byte
    exact ⟨by apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi],
     by apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 8 + i < 32 by omega],
     by apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 16 + i < 32 by omega],
     by apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 24 + i < 32 by omega],
     by apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi],
     by apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 8 + i < 32 by omega, show 32 + (8 + i) = 40 + i by omega],
     by apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 16 + i < 32 by omega, show 32 + (16 + i) = 48 + i by omega],
     by apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 24 + i < 32 by omega, show 32 + (24 + i) = 56 + i by omega]⟩
  have h32 : ∀ (b0 b1 b2 b3 : UInt8) (v : UInt32),
      b0 = v.toUInt8 → b1 = (v >>> 8).toUInt8 → b2 = (v >>> 16).toUInt8 → b3 = (v >>> 24).toUInt8 →
      (b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) = v := by
    intro b0 b1 b2 b3 v h0 h1 h2 h3; subst h0 h1 h2 h3
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
    have h4 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases h4 with hc | hc | hc | hc
    · simp [hc, hi, show i < 16 by omega, show i < 24 by omega]
    · simp [show ¬ (i < 8) by omega, show i < 16 by omega, show i < 24 by omega, show i - 8 < 8 by omega, hi, show 8 + (i - 8) = i by omega]
    · simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show i < 24 by omega, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega, hi, show 16 + (i - 16) = i by omega]
    · simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show i - 24 < 8 by omega, hi, show 24 + (i - 24) = i by omega]
  have hS := hs amount
  have hLo : (u64Byte amount 0).toUInt32 ||| (u64Byte amount 1).toUInt32 <<< 8 |||
      (u64Byte amount 2).toUInt32 <<< 16 ||| (u64Byte amount 3).toUInt32 <<< 24 = amount.toUInt32 :=
    h32 _ _ _ _ amount.toUInt32 (by simpa using hS.1) hS.2.1 hS.2.2.1 hS.2.2.2.1
  have hHi : (u64Byte amount 4).toUInt32 ||| (u64Byte amount 5).toUInt32 <<< 8 |||
      (u64Byte amount 6).toUInt32 <<< 16 ||| (u64Byte amount 7).toUInt32 <<< 24 = (amount >>> 32).toUInt32 :=
    h32 _ _ _ _ (amount >>> 32).toUInt32 (by simpa using hS.2.2.2.2.1) hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2
  rw [hLo, hHi]
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases hlt : k < 32
  · simp [hlt, hk]
  · simp [hlt, hk, show k - 32 < 32 by omega, show 32 + (k - 32) = k by omega]

private theorem validSerializedInput_parseStrict7_ok
    {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (hLen : 7 ≤ specs.length)
    (hND : ∀ j (hj : j < 7), (specs[j]'(by omega)).isDup = false) :
    Input.parseStrict7 input dupErr s =
      .ok (accPtr input specs 0, accPtr input specs 1, accPtr input specs 2,
           accPtr input specs 3, accPtr input specs 4, accPtr input specs 5, accPtr input specs 6,
           { ptr := afterAccsPtr input specs + 8, len := ixLen }, afterAccsPtr input specs + 8 + ixLen) s := by
  have hNDm : ∀ j (hj : j < 7), s.mem (accPtr input specs j) = ABI.nonDupMarker := fun j hj => by
    have hS := hv.slotsValid j (by omega); unfold ValidAccSlot at hS; simp only [hND j hj, Bool.false_eq_true, ↓reduceIte] at hS; exact hS.1
  unfold Input.parseStrict7
  exact step_ok (hv.parse7_valid hLen)
    (step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hNDm 0 (by decide), rfl⟩)
    (step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hNDm 1 (by decide), rfl⟩)
    (step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hNDm 2 (by decide), rfl⟩)
    (step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hNDm 3 (by decide), rfl⟩)
    (step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hNDm 4 (by decide), rfl⟩)
    (step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hNDm 5 (by decide), rfl⟩)
    (step_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hNDm 6 (by decide), rfl⟩) rfl)))))))

private theorem validSerializedInput_trailAccChain
    {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) :
    ∀ (rem k : Nat), k + rem = specs.length →
      (∀ j (hj : k ≤ j ∧ j < specs.length), (specs[j]'hj.2).isDup = false) →
      TrailAccChain s (accPtr input specs k) ((List.range rem).map (fun i => accPtr input specs (k + i))) := by
  intro rem; induction rem with
  | zero => intro _ _ _; exact .nil _
  | succ r ih =>
    intro k hk hND
    have hkLt : k < specs.length := by omega
    have hSlot := hv.slotsValid k hkLt; unfold ValidAccSlot at hSlot
    simp only [hND k ⟨Nat.le_refl _, hkLt⟩, Bool.false_eq_true, ↓reduceIte] at hSlot
    have hMap : (List.range (r + 1)).map (fun i => accPtr input specs (k + i)) =
        accPtr input specs k :: (List.range r).map (fun i => accPtr input specs ((k + 1) + i)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1; apply List.map_congr_left; intro i _; dsimp; congr 1; omega
    rw [hMap]
    exact .cons (accPtr input specs k) (accPtr input specs (k + 1)) _ hSlot.1
      (hv.nextCursor_at hkLt) (ih (k + 1) (by omega) (fun j hj => hND j ⟨by omega, hj.2⟩))

/-- Pure `Chain`-level freshness precondition for a single open leg `idx` against its live `Market` account `mktAcct` at `c.slot`. -/
structure ChainLegFresh (c : Chain) (progId : Pubkey) (pflAcct mktAcct : ChainAcct) (idx : Nat) : Prop where
  mktOwner      : mktAcct.owner = progId
  mktDataLen    : mktAcct.data.size = MktOff.size.toNat
  mktMagic      : byteArrayReadU32 mktAcct.data MktOff.magic.toNat = MAGIC_MARKET
  notBankrupt   : byteArrayRead pflAcct.data (144 + idx * 104 + LegOff.bankruptMark.toNat) = 0
  entryKEq      :
    let lpOff := 144 + idx * 104
    let side := byteArrayRead pflAcct.data (lpOff + LegOff.side.toNat)
    byteArrayReadU64 pflAcct.data (lpOff + LegOff.entryK.toNat) =
      byteArrayReadU64 mktAcct.data (if side == SIDE_LONG then MktOff.kLong.toNat else MktOff.kShort.toNat)
  postOracOk    :
    byteArrayReadU64 mktAcct.data MktOff.lastOracleSlot.toNat ≠ c.slot ∨
      byteArrayRead pflAcct.data (144 + idx * 104 + LegOff.postOracle.toNat) = 1
  effRawNoOv    :
    let lpOff := 144 + idx * 104
    let side := byteArrayRead pflAcct.data (lpOff + LegOff.side.toNat)
    let rawB := byteArrayReadU64 pflAcct.data (lpOff + LegOff.rawBasis.toNat)
    let adl  := byteArrayReadU64 mktAcct.data (if side == SIDE_LONG then MktOff.adlLong.toNat else MktOff.adlShort.toNat)
    rawB.toNat * adl.toNat / ADL_ONE.toNat < 2 ^ 64
  marginNoOv1   :
    let lpOff  := 144 + idx * 104
    let side   := byteArrayRead pflAcct.data (lpOff + LegOff.side.toNat)
    let rawB   := byteArrayReadU64 pflAcct.data (lpOff + LegOff.rawBasis.toNat)
    let adl    := byteArrayReadU64 mktAcct.data (if side == SIDE_LONG then MktOff.adlLong.toNat else MktOff.adlShort.toNat)
    let effRaw := UInt64.ofNat (rawB.toNat * adl.toNat / ADL_ONE.toNat)
    let markP  := byteArrayReadU64 mktAcct.data MktOff.markPrice.toNat
    (effRaw.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64
  marginNoOv2   :
    let lpOff  := 144 + idx * 104
    let side   := byteArrayRead pflAcct.data (lpOff + LegOff.side.toNat)
    let rawB   := byteArrayReadU64 pflAcct.data (lpOff + LegOff.rawBasis.toNat)
    let adl    := byteArrayReadU64 mktAcct.data (if side == SIDE_LONG then MktOff.adlLong.toNat else MktOff.adlShort.toNat)
    let effRaw := UInt64.ofNat (rawB.toNat * adl.toNat / ADL_ONE.toNat)
    let markP  := byteArrayReadU64 mktAcct.data MktOff.markPrice.toNat
    let mmBps  := byteArrayReadU64 mktAcct.data MktOff.mmBps.toNat
    (((effRaw.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat +
      BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64
  cachedMmMatch :
    let lpOff  := 144 + idx * 104
    let side   := byteArrayRead pflAcct.data (lpOff + LegOff.side.toNat)
    let rawB   := byteArrayReadU64 pflAcct.data (lpOff + LegOff.rawBasis.toNat)
    let adl    := byteArrayReadU64 mktAcct.data (if side == SIDE_LONG then MktOff.adlLong.toNat else MktOff.adlShort.toNat)
    let effRaw := UInt64.ofNat (rawB.toNat * adl.toNat / ADL_ONE.toNat)
    let markP  := byteArrayReadU64 mktAcct.data MktOff.markPrice.toNat
    let mmBps  := byteArrayReadU64 mktAcct.data MktOff.mmBps.toNat
    let minMm  := byteArrayReadU64 mktAcct.data MktOff.minMm.toNat
    let exp0   := specMarginWithFloor effRaw markP mmBps minMm
    (byteArrayReadU64 pflAcct.data (lpOff + LegOff.cachedMm.toNat)).toNat =
      if rawB.toNat > 0 ∧ exp0 < minMm.toNat then minMm.toNat else exp0

/-- Pure `Chain`-level preconditions for a user `u` to withdraw `amount` from their portfolio
    `pKey` (flat OR active `0..8` fresh legs listed in `trailMktKeys`) into `destTokKey`. -/
structure ChainWithdrawReady (c : Chain) (progId dexKey pKey u destTokKey mintKey vaultKey : Pubkey)
    (trailMktKeys : List Pubkey) (amount : UInt64)
    (dexAcct pflAcct destTok mintAcct vaultTok : ChainAcct) : Prop where
  dataBounded  : ChainDataBounded c
  trailLenLe   : trailMktKeys.length ≤ 8
  keysNodup    : (dexKey :: pKey :: u :: destTokKey :: mintKey :: vaultKey :: splTokenProgId :: trailMktKeys).Nodup
  hDex         : c.accts dexKey = some dexAcct
  hPfl         : c.accts pKey = some pflAcct
  hDest        : c.accts destTokKey = some destTok
  hMint        : c.accts mintKey = some mintAcct
  hVault       : c.accts vaultKey = some vaultTok
  dexOwner     : dexAcct.owner = progId
  dexSize      : dexAcct.data.size = DexOff.size.toNat
  dexMagic     : byteArrayReadU32 dexAcct.data DexOff.magic.toNat = MAGIC_DEX
  dexMint      : byteArrayReadPubkey dexAcct.data DexOff.quoteMint.toNat = mintKey
  dexVault     : byteArrayReadPubkey dexAcct.data DexOff.vaultPda.toNat = vaultKey
  pflOwner     : pflAcct.owner = progId
  pflSize      : pflAcct.data.size = PflOff.size.toNat
  pflMagic     : byteArrayReadU32 pflAcct.data PflOff.magic.toNat = MAGIC_PORTFOLIO
  pflDex       : byteArrayReadPubkey pflAcct.data PflOff.dex.toNat = dexKey
  pflUser      : byteArrayReadPubkey pflAcct.data PflOff.owner.toNat = u
  mintOwner    : mintAcct.owner = splTokenProgId
  mintSize     : mintAcct.data.size = 82
  mintInit     : byteArrayRead mintAcct.data 45 = 1
  mintDec      : byteArrayRead mintAcct.data 44 = byteArrayRead dexAcct.data DexOff.decimals.toNat
  vaultInit    : vaultTok.isInitSplTokenV1
  vaultMint    : vaultTok.splMint = mintKey
  vaultAuth    : vaultTok.splOwner = vaultKey
  vaultNonNat  : vaultTok.splIsNative = 0
  destInit     : destTok.isInitSplTokenV1
  destMint     : destTok.splMint = mintKey
  destNonNat   : destTok.splIsNative = 0
  vaultPdaOk   : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey
                   (byteArrayRead dexAcct.data DexOff.vaultBump.toNat)) (pubkeyToBytes progId) = pubkeyToBytes vaultKey
  vaultPdaOffCurve : ConcreteIsOffCurvePda vaultKey
  legsFresh    : ∀ idx : Nat, idx < 8 →
                   let lpOff := 144 + idx * 104
                   byteArrayRead pflAcct.data (lpOff + LegOff.active.toNat) ≠ 0 →
                   byteArrayRead pflAcct.data (lpOff + LegOff.side.toNat) ≠ SIDE_FLAT →
                     let mk := byteArrayReadPubkey pflAcct.data (lpOff + LegOff.market.toNat)
                     byteArrayReadU64 pflAcct.data (lpOff + LegOff.lastRefreshSlot.toNat) = c.slot ∧
                     byteArrayRead pflAcct.data (lpOff + LegOff.bankruptMark.toNat) = 0 ∧
                     (byteArrayReadU64 pflAcct.data (lpOff + LegOff.cachedMm.toNat)).toNat ≤
                       (byteArrayReadU64 pflAcct.data (lpOff + LegOff.lockedMm.toNat)).toNat ∧
                     mk ∈ trailMktKeys ∧
                     ∃ mktAcct, c.accts mk = some mktAcct ∧ ChainLegFresh c progId pflAcct mktAcct idx
  amtPos       : amount > 0
  capGe        : amount.toNat ≤ (byteArrayReadU64 pflAcct.data PflOff.capital.toNat).toNat
  noOvTot      : ((byteArrayReadU64 pflAcct.data PflOff.capital.toNat).toNat - amount.toNat) +
                   (byteArrayReadU64 pflAcct.data PflOff.totalLockedMm.toNat).toNat < 2 ^ 64
  imOk         : (byteArrayReadU64 pflAcct.data PflOff.totalIm.toNat).toNat ≤
                   ((byteArrayReadU64 pflAcct.data PflOff.capital.toNat).toNat - amount.toNat) +
                   (byteArrayReadU64 pflAcct.data PflOff.totalLockedMm.toNat).toNat
  totCapGe     : amount.toNat ≤ (byteArrayReadU64 dexAcct.data DexOff.totalCapital.toNat).toNat
  vaultBalGe   : amount.toNat ≤ (byteArrayReadU64 dexAcct.data DexOff.vaultBalance.toNat).toNat
  splBalGe     : amount.toNat ≤ vaultTok.splAmount.toNat
  splNoOv      : destTok.splAmount.toNat + amount.toNat < 2 ^ 64

private theorem withdrawMetas_trail_key
    (dexKey pKey u destTokKey mintKey vaultKey : Pubkey) (trailMktKeys : List Pubkey)
    (k : Nat) (hk : k < trailMktKeys.length) :
    ((withdrawMetas dexKey pKey u destTokKey mintKey vaultKey trailMktKeys)[7 + k]'(by simp [withdrawMetas]; omega)).key =
      trailMktKeys[k]'hk := by
  have hGet : (withdrawMetas dexKey pKey u destTokKey mintKey vaultKey trailMktKeys)[7 + k]'(by simp [withdrawMetas]; omega) =
      { key := trailMktKeys[k]'hk, isWritable := false } := by
    unfold withdrawMetas; rw [List.getElem_append_right (by simp)]; simp
  exact congrArg TxAccMeta.key hGet

private theorem p7_chain_withdraw_legsFresh
    {c : Chain} {progId dexKey pKey u destTokKey mintKey vaultKey : Pubkey}
    {trailMktKeys : List Pubkey} {amount : UInt64} {dexAcct pflAcct destTok mintAcct vaultTok : ChainAcct}
    (hReady : ChainWithdrawReady c progId dexKey pKey u destTokKey mintKey vaultKey trailMktKeys amount dexAcct pflAcct destTok mintAcct vaultTok)
    (hB : AgaveTxBounds c (withdrawMetas dexKey pKey u destTokKey mintKey vaultKey trailMktKeys) [u] (withdrawIx amount))
    (hAllND : ∀ j (hj : j < (withdrawMetas dexKey pKey u destTokKey mintKey vaultKey trailMktKeys).length),
      ((txAccSpecs c (withdrawMetas dexKey pKey u destTokKey mintKey vaultKey trailMktKeys) [u])[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let metas := withdrawMetas dexKey pKey u destTokKey mintKey vaultKey trailMktKeys
    let ix := withdrawIx amount; let sPre := serializeTx c metas [u] ix progId; let specs := txAccSpecs c metas [u]
    ActiveLegsFresh sPre (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) sPre.slot
      ((List.range trailMktKeys.length).map (fun k => accPtr ACC_MEM_LO specs (7 + k))) := by
  intro metas ix sPre specs
  change AgaveTxBounds c metas [u] ix at hB
  change ∀ j (hj : j < metas.length), (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false at hAllND
  have hMLen : metas.length = 7 + trailMktKeys.length := by simp [metas, withdrawMetas]; omega
  have hPflSzN : PflOff.size.toNat = 976 := rfl
  have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have h := (serializeTx_slot_info c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega))).2.1
    change (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty pKey).data.size + _ < _ at h
    unfold Chain.acctOrEmpty at h; rw [hReady.hPfl, hReady.pflSize] at h; exact h
  have hPidVal : readPubkey sPre (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = progId := serializeTx_progId_eq c metas [u] ix progId hB
  have hLegOffAdd : ∀ (idx : Nat) (off : UInt64), idx < 8 → off.toNat ≤ 104 →
      Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (UInt64.ofNat idx) + off =
        AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat (144 + idx * 104 + off.toNat) := fun idx off hidx ho => by
    have hFD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
    have hLP := legPtrAt_toNat_le (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) idx (by omega) hidx
    apply UInt64.toNat_inj.mp; rw [u64_add_toNat_noWrap (by omega), hLP, u64_add_ofNat_toNat_noWrap (by omega)]; omega
  intro idx hidx lp hAct hSide
  have hPflB : ∀ off : UInt64, off.toNat < 104 → sPre.mem (lp + off) = byteArrayRead pflAcct.data (144 + idx * 104 + off.toNat) := fun off ho => by
    change sPre.readU8 (Program.legPtrAt _ _ + off) = _; rw [hLegOffAdd idx off hidx (by omega)]
    have h := serializeTx_slot_readU8_at c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega)) hReady.hPfl (UInt64.ofNat (144 + idx * 104 + off.toNat)) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hReady.pflSize]; omega)
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 144 + idx * 104 + off.toNat < 2 ^ 64 by omega)] using h
  have hPfl64 : ∀ off : UInt64, off.toNat + 8 ≤ 104 → sPre.readU64 (lp + off) = byteArrayReadU64 pflAcct.data (144 + idx * 104 + off.toNat) := fun off ho => by
    change sPre.readU64 (Program.legPtrAt _ _ + off) = _; rw [hLegOffAdd idx off hidx (by omega)]
    have h := serializeTx_slot_readU64_at c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega)) hReady.hPfl (UInt64.ofNat (144 + idx * 104 + off.toNat)) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hReady.pflSize]; omega)
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 144 + idx * 104 + off.toNat < 2 ^ 64 by omega)] using h
  have hPflPk : ∀ off : UInt64, off.toNat + 32 ≤ 104 → readPubkey sPre (lp + off) = byteArrayReadPubkey pflAcct.data (144 + idx * 104 + off.toNat) := fun off ho => by
    change readPubkey sPre (Program.legPtrAt _ _ + off) = _; rw [hLegOffAdd idx off hidx (by omega)]
    have h := serializeTx_slot_readPubkey_at c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega)) hReady.hPfl (UInt64.ofNat (144 + idx * 104 + off.toNat)) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hReady.pflSize]; omega)
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 144 + idx * 104 + off.toNat < 2 ^ 64 by omega)] using h
  rw [hPflB LegOff.active (by decide)] at hAct; rw [hPflB LegOff.side (by decide)] at hSide
  obtain ⟨hRS, hBk, hLm, hMkIn, mktAcct, hMktAcct, hCLF⟩ := hReady.legsFresh idx hidx hAct hSide
  obtain ⟨k0, hk0, hk0Eq⟩ := List.mem_iff_getElem.mp hMkIn
  refine ⟨(hPfl64 LegOff.lastRefreshSlot (by decide)).trans hRS, (hPflB LegOff.bankruptMark (by decide)).trans hBk,
    by rw [hPfl64 LegOff.cachedMm (by decide), hPfl64 LegOff.lockedMm (by decide)]; exact hLm,
    ⟨accPtr ACC_MEM_LO specs (7 + k0), List.mem_map.mpr ⟨k0, List.mem_range.mpr hk0, rfl⟩,
      by rw [serializeTx_slot_accKey c metas [u] ix progId hB (by omega) (hAllND (7 + k0) (by omega)),
             withdrawMetas_trail_key _ _ _ _ _ _ _ k0 hk0, hk0Eq, hPflPk LegOff.market (by decide)]⟩, ?_⟩
  intro m hm hmk; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk
  have hKeyEq : (metas[7 + k]'(by omega)).key = byteArrayReadPubkey pflAcct.data (144 + idx * 104 + LegOff.market.toNat) := by
    rw [serializeTx_slot_accKey c metas [u] ix progId hB (by omega) (hAllND (7 + k) (by omega)), hPflPk LegOff.market (by decide)] at hmk; exact hmk
  have hMA : c.accts (metas[7 + k]'(by omega)).key = some mktAcct := by rw [hKeyEq]; exact hMktAcct
  have hOrM : c.acctOrEmpty (metas[7 + k]'(by omega)).key = mktAcct := by unfold Chain.acctOrEmpty; rw [hMA]
  have hSideEq := hPflB LegOff.side (by decide)
  have hKOffFit : (if byteArrayRead pflAcct.data (144 + idx * 104 + LegOff.side.toNat) == SIDE_LONG then MktOff.kLong else MktOff.kShort).toNat + 8 ≤ MktOff.size.toNat := by split <;> decide
  have hAOffFit : (if byteArrayRead pflAcct.data (144 + idx * 104 + LegOff.side.toNat) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort).toNat + 8 ≤ MktOff.size.toNat := by split <;> decide
  have hMkt64 : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (7 + k)) + off) = byteArrayReadU64 mktAcct.data off.toNat := fun off ho =>
    serializeTx_slot_readU64_at c metas [u] ix progId hB (by omega) (hAllND (7 + k) (by omega)) hMA off (by rw [hCLF.mktDataLen]; exact ho)
  have hRawBEq := hPfl64 LegOff.rawBasis (by decide)
  have hAdlEq : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (7 + k)) +
      if byteArrayRead pflAcct.data (144 + idx * 104 + LegOff.side.toNat) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) =
      byteArrayReadU64 mktAcct.data (if byteArrayRead pflAcct.data (144 + idx * 104 + LegOff.side.toNat) == SIDE_LONG then MktOff.adlLong.toNat else MktOff.adlShort.toNat) := by
    rw [hMkt64 _ hAOffFit]; split <;> rfl
  exact
    { mktOwner := by rw [hPidVal, serializeTx_slot_accOwner c metas [u] ix progId hB (by omega) (hAllND (7 + k) (by omega)), hOrM]; exact hCLF.mktOwner
      mktDataLen := by rw [serializeTx_slot_accDataLen c metas [u] ix progId hB (by omega) (hAllND (7 + k) (by omega)), hOrM, hCLF.mktDataLen]; rfl
      mktMagic := (serializeTx_slot_readU32_at c metas [u] ix progId hB (by omega) (hAllND (7 + k) (by omega)) hMA MktOff.magic (by rw [hCLF.mktDataLen]; decide)).trans hCLF.mktMagic
      notBankrupt := (hPflB LegOff.bankruptMark (by decide)).trans hCLF.notBankrupt
      entryKEq := by
        dsimp only; rw [hSideEq, hPfl64 LegOff.entryK (by decide), hMkt64 _ hKOffFit]
        have hE := hCLF.entryKEq; dsimp only at hE
        by_cases hS : (byteArrayRead pflAcct.data (144 + idx * 104 + LegOff.side.toNat) == SIDE_LONG) = true <;>
          simp only [hS, Bool.false_eq_true, ↓reduceIte] at hE ⊢ <;> exact hE
      postOracOk := by rw [hMkt64 MktOff.lastOracleSlot (by decide), hPflB LegOff.postOracle (by decide)]; exact hCLF.postOracOk
      effRawNoOv := by dsimp only; rw [hSideEq, hRawBEq, hAdlEq]; exact hCLF.effRawNoOv
      marginNoOv1 := by dsimp only; rw [hSideEq, hRawBEq, hAdlEq, hMkt64 MktOff.markPrice (by decide)]; exact hCLF.marginNoOv1
      marginNoOv2 := by dsimp only; rw [hSideEq, hRawBEq, hAdlEq, hMkt64 MktOff.markPrice (by decide), hMkt64 MktOff.mmBps (by decide)]; exact hCLF.marginNoOv2
      cachedMmMatch := by dsimp only; rw [hSideEq, hRawBEq, hAdlEq, hMkt64 MktOff.markPrice (by decide), hMkt64 MktOff.mmBps (by decide), hMkt64 MktOff.minMm (by decide), hPfl64 LegOff.cachedMm (by decide)]; exact hCLF.cachedMmMatch }

/-- **P7 Chain-Level Withdrawal Liveness (`p7_chain_withdraw_tx_exists`)** via `ChainLiveness`. -/
theorem p7_chain_withdraw_tx_exists
    {c : Chain} {progId dexKey pKey u destTokKey mintKey vaultKey : Pubkey}
    {trailMktKeys : List Pubkey} {amount : UInt64} {dexAcct pflAcct destTok mintAcct vaultTok : ChainAcct}
    (hReady : ChainWithdrawReady c progId dexKey pKey u destTokKey mintKey vaultKey trailMktKeys amount dexAcct pflAcct destTok mintAcct vaultTok) :
    let metas := withdrawMetas dexKey pKey u destTokKey mintKey vaultKey trailMktKeys
    let ix    := withdrawIx amount
    let c'    := executeChainTxn c progId Program.dispatch metas [u] ix
    AgaveTxBounds c metas [u] ix ∧
    (∃ sPost, Program.dispatch ACC_MEM_LO (serializeTx c metas [u] ix progId) = .ok () sPost) ∧
    chainPflCapital c' pKey = chainPflCapital c pKey - amount ∧
    (∃ destA', c'.accts destTokKey = some destA' ∧ destA'.splAmount = destTok.splAmount + amount) ∧
    (∃ vaultA', c'.accts vaultKey = some vaultA' ∧ vaultA'.splAmount = vaultTok.splAmount - amount) := by
  intro metas ix c'
  have hMLen : metas.length = 7 + trailMktKeys.length := by simp [metas, withdrawMetas]; omega
  have hB : AgaveTxBounds c metas [u] ix := agaveTxBounds_of_chainDataBounded c metas [u] ix hReady.dataBounded
    (by have := hReady.trailLenLe; have : MAX_TX_ACCOUNTS = 255 := rfl; omega) (by change 9 ≤ PACKET_DATA_SIZE; decide)
  let sPre := serializeTx c metas [u] ix progId; let specs := txAccSpecs c metas [u]
  have hMetaKeys : metas.map TxAccMeta.key = dexKey :: pKey :: u :: destTokKey :: mintKey :: vaultKey :: splTokenProgId :: trailMktKeys := by
    simp [metas, withdrawMetas, List.map_map, Function.comp_def]
  have hAllND : ∀ j (hj : j < metas.length), (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false :=
    txAccSpecs_all_nonDup_of_nodup c metas [u] (by rw [hMetaKeys]; exact hReady.keysNodup)
  have hv : ValidSerializedInput sPre ACC_MEM_LO specs (UInt64.ofNat ix.size) := serializeTx_valid_input_of_bounds c metas [u] ix progId hB
  let pDex := accPtr ACC_MEM_LO specs 0; let pPfl := accPtr ACC_MEM_LO specs 1; let pOwn := accPtr ACC_MEM_LO specs 2
  let pDest := accPtr ACC_MEM_LO specs 3; let pMint := accPtr ACC_MEM_LO specs 4; let pVault := accPtr ACC_MEM_LO specs 5
  let pTok := accPtr ACC_MEM_LO specs 6; let ixPtr := afterAccsPtr ACC_MEM_LO specs + 8; let pidPtr := ixPtr + UInt64.ofNat ix.size
  have hOrDex : c.acctOrEmpty dexKey = dexAcct := by unfold Chain.acctOrEmpty; rw [hReady.hDex]
  have hOrPfl : c.acctOrEmpty pKey = pflAcct := by unfold Chain.acctOrEmpty; rw [hReady.hPfl]
  have hOrDest : c.acctOrEmpty destTokKey = destTok := by unfold Chain.acctOrEmpty; rw [hReady.hDest]
  have hOrMint : c.acctOrEmpty mintKey = mintAcct := by unfold Chain.acctOrEmpty; rw [hReady.hMint]
  have hOrVault : c.acctOrEmpty vaultKey = vaultTok := by unfold Chain.acctOrEmpty; rw [hReady.hVault]
  have hSepStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := (by decide)
  have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSzN : DexOff.size.toNat = 128 := rfl; have hPflSzN : PflOff.size.toNat = 976 := rfl; have hMktSzN : MktOff.size.toNat = 400 := rfl
  have hVSize165 : vaultTok.data.size = 165 := hReady.vaultInit.2.1; have hDSize165 : destTok.data.size = 165 := hReady.destInit.2.1
  have hPidVal : readPubkey sPre pidPtr = progId := serializeTx_progId_eq c metas [u] ix progId hB
  have hInfo : ∀ j (hj : j < metas.length), ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat ∧
      (accPtr ACC_MEM_LO specs j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := fun j hj =>
    let h := serializeTx_slot_info c metas [u] ix progId hB hj (hAllND j hj); ⟨h.1, h.2.1⟩
  have hP0 := hInfo 0 (by omega); have hP1 := hInfo 1 (by omega); have hP3 := hInfo 3 (by omega)
  have hP4 := hInfo 4 (by omega); have hP5 := hInfo 5 (by omega); have hP6 := hInfo 6 (by omega)
  change ACC_MEM_LO.toNat ≤ pDex.toNat ∧ pDex.toNat + 88 + (c.acctOrEmpty dexKey).data.size + _ < _ at hP0; rw [hOrDex, hReady.dexSize] at hP0
  change ACC_MEM_LO.toNat ≤ pPfl.toNat ∧ pPfl.toNat + 88 + (c.acctOrEmpty pKey).data.size + _ < _ at hP1; rw [hOrPfl, hReady.pflSize] at hP1
  change ACC_MEM_LO.toNat ≤ pDest.toNat ∧ pDest.toNat + 88 + (c.acctOrEmpty destTokKey).data.size + _ < _ at hP3; rw [hOrDest, hDSize165] at hP3
  change ACC_MEM_LO.toNat ≤ pMint.toNat ∧ pMint.toNat + 88 + (c.acctOrEmpty mintKey).data.size + _ < _ at hP4; rw [hOrMint, hReady.mintSize] at hP4
  change ACC_MEM_LO.toNat ≤ pVault.toNat ∧ pVault.toNat + 88 + (c.acctOrEmpty vaultKey).data.size + _ < _ at hP5; rw [hOrVault, hVSize165] at hP5
  change ACC_MEM_LO.toNat ≤ pTok.toNat ∧ pTok.toNat + 88 + (c.acctOrEmpty splTokenProgId).data.size + _ < _ at hP6
  have hPidBnd := serializeTx_nonDup_disj_progId c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega))
  change pDex.toNat + 88 + (c.acctOrEmpty dexKey).data.size + _ ≤ pidPtr.toNat ∧ pidPtr.toNat + 32 < 2 ^ 64 at hPidBnd; rw [hOrDex, hReady.dexSize] at hPidBnd
  have hMkDisj : ∀ {i j : Nat} (hi : i < metas.length) (hj : j < metas.length), i ≠ j → ∀ (li lj : UInt64),
      li.toNat ≤ 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size → lj.toNat ≤ 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
      spansDisjoint (accPtr ACC_MEM_LO specs i) li (accPtr ACC_MEM_LO specs j) lj := fun {i j} hi hj hne li lj hli hlj => by
    unfold spansDisjoint; dsimp only [specs]
    rcases serializeTx_nonDup_disj_slots c metas [u] ix progId hB hi hj hne (hAllND i hi) (hAllND j hj) with h | h
    · left; omega
    · right; omega
  have hDisjVD : spansDisjoint (AccountView.dataPtr pVault + 64) 8 (AccountView.dataPtr pDest + 64) 8 := by
    have hD := serializeTx_nonDup_disj_slots c metas [u] ix progId hB (i := 5) (j := 3) (by omega) (by omega) (by decide) (hAllND 5 (by omega)) (hAllND 3 (by omega))
    change pVault.toNat + 88 + (c.acctOrEmpty vaultKey).data.size + _ ≤ pDest.toNat ∨ pDest.toNat + 88 + (c.acctOrEmpty destTokKey).data.size + _ ≤ pVault.toNat at hD
    rw [hOrVault, hOrDest, hVSize165, hDSize165] at hD
    have hV64 : (AccountView.dataPtr pVault + 64).toNat = pVault.toNat + 152 := by have := dataPtr_toNat_of_lt (a := pVault) (by omega); have : (64 : UInt64).toNat = 64 := rfl; rw [u64_add_toNat_noWrap (by omega), this]; omega
    have hD64 : (AccountView.dataPtr pDest + 64).toNat = pDest.toNat + 152 := by have := dataPtr_toNat_of_lt (a := pDest) (by omega); have : (64 : UInt64).toNat = 64 := rfl; rw [u64_add_toNat_noWrap (by omega), this]; omega
    unfold spansDisjoint; rw [hV64, hD64]; have : (8 : UInt64).toNat = 8 := rfl
    rcases hD with h | h
    · left; omega
    · right; omega
  have hND3 := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hReady.keysNodup).2).2).2
  have hDestNeV : destTokKey ≠ vaultKey := fun h => (List.nodup_cons.mp hND3).1 (by simp [h])
  have hMintNeD : mintKey ≠ destTokKey := fun h => (List.nodup_cons.mp hND3).1 (by simp [h])
  have hIx0 : sPre.mem ixPtr = IxOp.withdrawCollateral := by
    have h := serializeTx_ix_readU8 c metas [u] ix progId hB 0 (by change 0 < 9; decide); rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h; exact h
  have hAmtLoad : sPre.readU64 (ixPtr + 1) = amount := by
    have hBno : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + ix.size + 32 < 2 ^ 64 := hB.2.2
    have hIxSz9 : ix.size = 9 := rfl
    have hIxPtrN : ixPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 := by
      have hAft : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs := hv.accPtr_toNat (Nat.le_refl _)
      have : (8 : UInt64).toNat = 8 := rfl; rw [u64_add_toNat_noWrap (by omega), hAft, this]
    have hIx1N : (ixPtr + 1).toNat = ixPtr.toNat + 1 := by have : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
    have hEqB : ∀ k : Nat, k < 8 → sPre.mem (ixPtr + 1 + UInt64.ofNat k) = byteArrayRead ix (1 + k) := fun k hk => by
      rw [show ixPtr + 1 + UInt64.ofNat k = ixPtr + UInt64.ofNat (1 + k) from UInt64.toNat_inj.mp (by rw [u64_add_ofNat_toNat_noWrap (by omega), hIx1N, u64_add_ofNat_toNat_noWrap (by omega)]; omega)]
      exact serializeTx_ix_readU8 c metas [u] ix progId hB (1 + k) (by omega)
    have hEqB4 : ∀ k : Nat, k < 4 → sPre.mem (ixPtr + 1 + 4 + UInt64.ofNat k) = byteArrayRead ix (5 + k) := fun k hk => by
      have hp4 : (ixPtr + 1 + 4).toNat = ixPtr.toNat + 5 := by have : (4 : UInt64).toNat = 4 := rfl; rw [u64_add_toNat_noWrap (by omega), hIx1N, this]
      rw [show ixPtr + 1 + 4 + UInt64.ofNat k = ixPtr + UInt64.ofNat (5 + k) from UInt64.toNat_inj.mp (by rw [u64_add_ofNat_toNat_noWrap (by omega), hp4, u64_add_ofNat_toNat_noWrap (by omega)]; omega)]
      exact serializeTx_ix_readU8 c metas [u] ix progId hB (5 + k) (by omega)
    rw [← withdrawIx_amount amount]; unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
    rw [show sPre.mem (ixPtr + 1) = byteArrayRead ix 1 from by simpa [u64_add_0] using hEqB 0 (by decide),
        show sPre.mem (ixPtr + 1 + 1) = byteArrayRead ix 2 from hEqB 1 (by decide),
        show sPre.mem (ixPtr + 1 + 2) = byteArrayRead ix 3 from hEqB 2 (by decide),
        show sPre.mem (ixPtr + 1 + 3) = byteArrayRead ix 4 from hEqB 3 (by decide),
        show sPre.mem (ixPtr + 1 + 4) = byteArrayRead ix 5 from hEqB 4 (by decide),
        show sPre.mem (ixPtr + 1 + 4 + 1) = byteArrayRead ix 6 from hEqB4 1 (by decide),
        show sPre.mem (ixPtr + 1 + 4 + 2) = byteArrayRead ix 7 from hEqB4 2 (by decide),
        show sPre.mem (ixPtr + 1 + 4 + 3) = byteArrayRead ix 8 from hEqB4 3 (by decide)]
  let trailAccs : List AccountView := (List.range trailMktKeys.length).map (fun k => accPtr ACC_MEM_LO specs (7 + k))
  have hTrailHi : ∀ m ∈ trailAccs, STACK_MEM_HI.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 := fun m hm => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; have hIk := hInfo (7 + k) (by omega); exact ⟨by omega, by omega⟩
  have hSplVPre := serializeTx_slot_splAmount c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega)) hReady.hVault (by omega)
  have hSplDPre := serializeTx_slot_splAmount c metas [u] ix progId hB (j := 3) (by omega) (hAllND 3 (by omega)) hReady.hDest (by omega)
  have hCapPre  := serializeTx_slot_readU64_at c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega)) hReady.hPfl PflOff.capital (by rw [hReady.pflSize]; decide)
  have hLockPre := serializeTx_slot_readU64_at c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega)) hReady.hPfl PflOff.totalLockedMm (by rw [hReady.pflSize]; decide)
  have hImPre   := serializeTx_slot_readU64_at c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega)) hReady.hPfl PflOff.totalIm (by rw [hReady.pflSize]; decide)
  have hTCPre   := serializeTx_slot_readU64_at c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega)) hReady.hDex DexOff.totalCapital (by rw [hReady.dexSize]; decide)
  have hVBPre   := serializeTx_slot_readU64_at c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega)) hReady.hDex DexOff.vaultBalance (by rw [hReady.dexSize]; decide)
  have hDecPre  := serializeTx_slot_readU8_at  c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega)) hReady.hDex DexOff.decimals (by rw [hReady.dexSize]; decide)
  have hBumpPre := serializeTx_slot_readU8_at  c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega)) hReady.hDex DexOff.vaultBump (by rw [hReady.dexSize]; decide)
  have hSz0 : (88 + DexOff.size).toNat ≤ 88 + (c.acctOrEmpty dexKey).data.size := by rw [hOrDex, hReady.dexSize]; decide
  have hSz1 : (88 + PflOff.size).toNat ≤ 88 + (c.acctOrEmpty pKey).data.size := by rw [hOrPfl, hReady.pflSize]; decide
  have hSz3 : ((88 : UInt64) + 165).toNat ≤ 88 + (c.acctOrEmpty destTokKey).data.size := by rw [hOrDest, hDSize165]; decide
  have hSz4 : ((88 : UInt64) + 82).toNat ≤ 88 + (c.acctOrEmpty mintKey).data.size := by rw [hOrMint, hReady.mintSize]; decide
  have hSz5 : ((88 : UInt64) + 165).toNat ≤ 88 + (c.acctOrEmpty vaultKey).data.size := by rw [hOrVault, hVSize165]; decide
  obtain ⟨sPost, hOp7Ok, hCapPost, _, _, hVBalPost, hDBalPost, hPostFrame⟩ :=
    op7_withdraw_succeeds_active (input := ACC_MEM_LO) (dex := pDex) (pfl := pPfl) (owner := pOwn) (destTok := pDest)
      (mint := pMint) (vaultPda := pVault) (tokProg := pTok) (ix := { ptr := ixPtr, len := UInt64.ofNat ix.size }) (progId := pidPtr)
      (amount := amount) (trailAccs := trailAccs) (trailStart := accPtr ACC_MEM_LO specs 7) (s := sPre)
      (validSerializedInput_parseStrict7_ok hv (by rw [txAccSpecs_length]; omega) (fun j hj => hAllND j (by omega)))
      rfl (by change 1024 ≤ STACK_MEM_HI.toNat; omega) (Nat.le_refl _) (Nat.zero_le _)
      (by change (pubkeyToBytes progId).length = 32; unfold pubkeyToBytes; simp [u64ToLeBytes])
      (Nat.le_of_lt hSepStack) (by decide) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hMkDisj (i := 0) (j := 1) (by omega) (by omega) (by decide) _ _ hSz0 hSz1)
      (hMkDisj (i := 0) (j := 5) (by omega) (by omega) (by decide) _ _ hSz0 hSz5)
      (hMkDisj (i := 0) (j := 4) (by omega) (by omega) (by decide) _ _ hSz0 hSz4)
      (hMkDisj (i := 0) (j := 3) (by omega) (by omega) (by decide) _ _ hSz0 hSz3)
      (hMkDisj (i := 0) (j := 6) (by omega) (by omega) (by decide) _ _ hSz0 (Nat.le_add_right 88 _))
      (hMkDisj (i := 1) (j := 5) (by omega) (by omega) (by decide) _ _ hSz1 hSz5)
      (hMkDisj (i := 1) (j := 4) (by omega) (by omega) (by decide) _ _ hSz1 hSz4)
      (hMkDisj (i := 1) (j := 3) (by omega) (by omega) (by decide) _ _ hSz1 hSz3)
      (hMkDisj (i := 1) (j := 6) (by omega) (by omega) (by decide) _ _ hSz1 (Nat.le_add_right 88 _))
      hDisjVD (by change UInt64.ofNat 9 ≥ 9; decide) hAmtLoad hReady.amtPos
      ((serializeTx_slot_accIsSigner c metas [u] ix progId hB (j := 2) (by omega) (hAllND 2 (by omega))).mpr (List.mem_cons_self ..))
      ((serializeTx_slot_accIsWritable c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega))).mpr (metaIsWritable_of_getElem metas (j := 0) (by omega) rfl))
      ((serializeTx_slot_accIsWritable c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega))).mpr (metaIsWritable_of_getElem metas (j := 1) (by omega) rfl))
      ((serializeTx_slot_accIsWritable c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega))).mpr (metaIsWritable_of_getElem metas (j := 5) (by omega) rfl))
      ((serializeTx_slot_accIsWritable c metas [u] ix progId hB (j := 3) (by omega) (hAllND 3 (by omega))).mpr (metaIsWritable_of_getElem metas (j := 3) (by omega) rfl))
      (by rw [hPidVal, serializeTx_slot_accOwner c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega))]; change (c.acctOrEmpty dexKey).owner = progId; rw [hOrDex]; exact hReady.dexOwner)
      (by rw [serializeTx_slot_accDataLen c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega))]; change UInt64.ofNat (c.acctOrEmpty dexKey).data.size = _; rw [hOrDex, hReady.dexSize]; rfl)
      ((serializeTx_slot_readU32_at c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega)) hReady.hDex DexOff.magic (by rw [hReady.dexSize]; decide)).trans hReady.dexMagic)
      (by rw [hPidVal, serializeTx_slot_accOwner c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega))]; change (c.acctOrEmpty pKey).owner = progId; rw [hOrPfl]; exact hReady.pflOwner)
      (by rw [serializeTx_slot_accDataLen c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega))]; change UInt64.ofNat (c.acctOrEmpty pKey).data.size = _; rw [hOrPfl, hReady.pflSize]; rfl)
      ((serializeTx_slot_readU32_at c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega)) hReady.hPfl PflOff.magic (by rw [hReady.pflSize]; decide)).trans hReady.pflMagic)
      (by rw [serializeTx_slot_accKey c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega)), serializeTx_slot_readPubkey_at c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega)) hReady.hPfl PflOff.dex (by rw [hReady.pflSize]; decide)]; exact hReady.pflDex.symm)
      (by rw [serializeTx_slot_accKey c metas [u] ix progId hB (j := 2) (by omega) (hAllND 2 (by omega)), serializeTx_slot_readPubkey_at c metas [u] ix progId hB (j := 1) (by omega) (hAllND 1 (by omega)) hReady.hPfl PflOff.owner (by rw [hReady.pflSize]; decide)]; exact hReady.pflUser.symm)
      (serializeTx_slot_nonDup c metas [u] ix progId hB (j := 6) (by omega) (hAllND 6 (by omega)))
      (serializeTx_slot_nonDup c metas [u] ix progId hB (j := 4) (by omega) (hAllND 4 (by omega)))
      (serializeTx_slot_nonDup c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega)))
      (serializeTx_slot_accKey c metas [u] ix progId hB (j := 6) (by omega) (hAllND 6 (by omega)))
      (by rw [serializeTx_slot_accKey c metas [u] ix progId hB (j := 4) (by omega) (hAllND 4 (by omega)), serializeTx_slot_readPubkey_at c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega)) hReady.hDex DexOff.quoteMint (by rw [hReady.dexSize]; decide)]; exact hReady.dexMint.symm)
      (by rw [serializeTx_slot_accKey c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega)), serializeTx_slot_readPubkey_at c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega)) hReady.hDex DexOff.vaultPda (by rw [hReady.dexSize]; decide)]; exact hReady.dexVault.symm)
      (by rw [serializeTx_slot_accKey c metas [u] ix progId hB (j := 3) (by omega) (hAllND 3 (by omega)), serializeTx_slot_accKey c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega))]; exact hDestNeV)
      (by rw [serializeTx_slot_accKey c metas [u] ix progId hB (j := 4) (by omega) (hAllND 4 (by omega)), serializeTx_slot_accKey c metas [u] ix progId hB (j := 3) (by omega) (hAllND 3 (by omega))]; exact hMintNeD)
      (by rw [hv.numAccsEq, show specs.length = 7 + trailMktKeys.length by rw [txAccSpecs_length, hMLen]]; simp [trailAccs])
      (by have := hReady.trailLenLe; simp [trailAccs]; omega)
      (fun _ => hv.nextCursor_at (by rw [txAccSpecs_length]; omega)) hTrailHi
      (validSerializedInput_trailAccChain hv trailMktKeys.length 7 (by rw [txAccSpecs_length]; omega) (fun j hj => hAllND j (by rw [txAccSpecs_length] at hj; omega)))
      (p7_chain_withdraw_legsFresh hReady hB hAllND)
      (by rw [hCapPre]; exact hReady.capGe) (by rw [hCapPre, hLockPre]; exact hReady.noOvTot)
      (by rw [hCapPre, hLockPre, hImPre]; exact hReady.imOk) (by rw [hTCPre]; exact hReady.totCapGe) (by rw [hVBPre]; exact hReady.vaultBalGe)
      (by rw [serializeTx_slot_accOwner c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega))]; change (c.acctOrEmpty vaultKey).owner = _; rw [hOrVault]; exact hReady.vaultInit.1)
      (by rw [serializeTx_slot_accOwner c metas [u] ix progId hB (j := 4) (by omega) (hAllND 4 (by omega))]; change (c.acctOrEmpty mintKey).owner = _; rw [hOrMint]; exact hReady.mintOwner)
      (by rw [serializeTx_slot_accOwner c metas [u] ix progId hB (j := 3) (by omega) (hAllND 3 (by omega))]; change (c.acctOrEmpty destTokKey).owner = _; rw [hOrDest]; exact hReady.destInit.1)
      (by rw [serializeTx_slot_accDataLen c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega))]; change UInt64.ofNat (c.acctOrEmpty vaultKey).data.size = _; rw [hOrVault, hVSize165]; rfl)
      (by rw [serializeTx_slot_accDataLen c metas [u] ix progId hB (j := 4) (by omega) (hAllND 4 (by omega))]; change UInt64.ofNat (c.acctOrEmpty mintKey).data.size = _; rw [hOrMint, hReady.mintSize]; rfl)
      (by rw [serializeTx_slot_accDataLen c metas [u] ix progId hB (j := 3) (by omega) (hAllND 3 (by omega))]; change UInt64.ofNat (c.acctOrEmpty destTokKey).data.size = _; rw [hOrDest, hDSize165]; rfl)
      ((serializeTx_slot_readU8_at c metas [u] ix progId hB (j := 4) (by omega) (hAllND 4 (by omega)) hReady.hMint 45 (by rw [hReady.mintSize]; decide)).trans hReady.mintInit)
      (by change sPre.readU8 _ = sPre.readU8 _; rw [hDecPre]; exact (serializeTx_slot_readU8_at c metas [u] ix progId hB (j := 4) (by omega) (hAllND 4 (by omega)) hReady.hMint 44 (by rw [hReady.mintSize]; decide)).trans hReady.mintDec)
      ((serializeTx_slot_readU8_at c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega)) hReady.hVault 108 (by rw [hVSize165]; decide)).trans hReady.vaultInit.2.2)
      ((serializeTx_slot_readU8_at c metas [u] ix progId hB (j := 3) (by omega) (hAllND 3 (by omega)) hReady.hDest 108 (by rw [hDSize165]; decide)).trans hReady.destInit.2.2)
      (by rw [serializeTx_slot_accKey c metas [u] ix progId hB (j := 4) (by omega) (hAllND 4 (by omega))]; have h := serializeTx_slot_readPubkey_at c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega)) hReady.hVault 0 (by rw [hVSize165]; decide); rw [u64_add_0] at h; exact h.trans hReady.vaultMint)
      (by rw [serializeTx_slot_accKey c metas [u] ix progId hB (j := 4) (by omega) (hAllND 4 (by omega))]; have h := serializeTx_slot_readPubkey_at c metas [u] ix progId hB (j := 3) (by omega) (hAllND 3 (by omega)) hReady.hDest 0 (by rw [hDSize165]; decide); rw [u64_add_0] at h; exact h.trans hReady.destMint)
      ((serializeTx_slot_readU32_at c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega)) hReady.hVault 109 (by rw [hVSize165]; decide)).trans hReady.vaultNonNat)
      ((serializeTx_slot_readU32_at c metas [u] ix progId hB (j := 3) (by omega) (hAllND 3 (by omega)) hReady.hDest 109 (by rw [hDSize165]; decide)).trans hReady.destNonNat)
      (by rw [serializeTx_slot_accKey c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega))]; exact (serializeTx_slot_readPubkey_at c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega)) hReady.hVault 32 (by rw [hVSize165]; decide)).trans hReady.vaultAuth)
      (by rw [hSplVPre]; exact hReady.splBalGe) (by rw [hSplDPre]; exact hReady.splNoOv)
      (by change pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey sPre pDex) (sPre.readU8 (AccountView.dataPtr pDex + DexOff.vaultBump))) sPre.callerProgramId = _; rw [hBumpPre, serializeTx_slot_accKey c metas [u] ix progId hB (j := 0) (by omega) (hAllND 0 (by omega)), serializeTx_slot_accKey c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega))]; exact hReady.vaultPdaOk)
      (by rw [serializeTx_slot_accKey c metas [u] ix progId hB (j := 5) (by omega) (hAllND 5 (by omega))]; exact hReady.vaultPdaOffCurve)
  have hDispatchOk : Program.dispatch ACC_MEM_LO sPre = .ok () sPost := by
    unfold Program.dispatch
    refine step_ok hv.parseIxOnly_valid (step_req (by change decide (UInt64.ofNat 9 ≥ 1) = true; decide) (step_ld8 ?_))
    dsimp only; rw [u64_add_0, show sPre.readU8 ixPtr = IxOp.withdrawCollateral from hIx0]
    simp only [show (IxOp.withdrawCollateral == IxOp.initDex) = false by decide,
      show (IxOp.withdrawCollateral == IxOp.createMarket) = false by decide,
      show (IxOp.withdrawCollateral == IxOp.updateOracle) = false by decide,
      show (IxOp.withdrawCollateral == IxOp.initPortfolio) = false by decide,
      show (IxOp.withdrawCollateral == IxOp.depositCollateral) = false by decide,
      show (IxOp.withdrawCollateral == IxOp.withdrawCollateral) = true by decide, Bool.false_eq_true, ↓reduceIte]
    exact hOp7Ok
  have hC'Eq : c' = commitTx c metas [u] sPost := executeChainTxn_of_ok c progId Program.dispatch metas [u] ix hDispatchOk
  have hMetaEq : ∀ (j : Nat) (hj : j < metas.length) (x : UInt64), inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := fun j hj x hx => by
    have hLo := (hInfo j hj).1; have hHi := (hInfo j hj).2
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      rcases hx with h | h
      · have h1 := h.1; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at h1; omega
      · have h1 := h.1; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at h1; omega
    exact hPostFrame x (by omega)
      (inSlotOwnerDataLen_disj_data_span c metas [u] ix hB (i := 1) (j := j) (by omega) hj (hAllND 1 (by omega)) (hAllND j hj) PflOff.capital 8 (by change _ ≤ (c.acctOrEmpty pKey).data.size; rw [hOrPfl, hReady.pflSize]; decide) hx)
      (inSlotOwnerDataLen_disj_data_span c metas [u] ix hB (i := 0) (j := j) (by omega) hj (hAllND 0 (by omega)) (hAllND j hj) DexOff.totalCapital 8 (by change _ ≤ (c.acctOrEmpty dexKey).data.size; rw [hOrDex, hReady.dexSize]; decide) hx)
      (inSlotOwnerDataLen_disj_data_span c metas [u] ix hB (i := 0) (j := j) (by omega) hj (hAllND 0 (by omega)) (hAllND j hj) DexOff.vaultBalance 8 (by change _ ≤ (c.acctOrEmpty dexKey).data.size; rw [hOrDex, hReady.dexSize]; decide) hx)
      (inSlotOwnerDataLen_disj_data_span c metas [u] ix hB (i := 5) (j := j) (by omega) hj (hAllND 5 (by omega)) (hAllND j hj) 64 8 (by change _ ≤ (c.acctOrEmpty vaultKey).data.size; rw [hOrVault, hVSize165]; decide) hx)
      (inSlotOwnerDataLen_disj_data_span c metas [u] ix hB (i := 3) (j := j) (by omega) hj (hAllND 3 (by omega)) (hAllND j hj) 64 8 (by change _ ≤ (c.acctOrEmpty destTokKey).data.size; rw [hOrDest, hDSize165]; decide) hx)
  obtain ⟨pflA', hPflC', _, _, hCapEq'⟩ := commitTx_writable_slot_u64 c metas [u] ix progId sPost hB hReady.hPfl
    (j := 1) (by omega) rfl (hAllND 1 (by omega)) rfl (hMetaEq 1 (by omega)) PflOff.capital (by rw [hReady.pflSize]; decide) (hCapPost.trans (by rw [hCapPre]))
  obtain ⟨destA', hDestC', _, _, hDestAmt'⟩ := commitTx_writable_slot_splAmount c metas [u] ix progId sPost hB hReady.hDest (by omega)
    (j := 3) (by omega) rfl (hAllND 3 (by omega)) rfl (hMetaEq 3 (by omega)) (hDBalPost.trans (by rw [hSplDPre]))
  obtain ⟨vaultA', hVaultC', _, _, hVaultAmt'⟩ := commitTx_writable_slot_splAmount c metas [u] ix progId sPost hB hReady.hVault (by omega)
    (j := 5) (by omega) rfl (hAllND 5 (by omega)) rfl (hMetaEq 5 (by omega)) (hVBalPost.trans (by rw [hSplVPre]))
  refine ⟨hB, ⟨sPost, hDispatchOk⟩, ?_, ⟨destA', by rw [hC'Eq]; exact hDestC', hDestAmt'⟩, ⟨vaultA', by rw [hC'Eq]; exact hVaultC', hVaultAmt'⟩⟩
  unfold chainPflCapital Chain.acctOrEmpty; rw [hC'Eq, hPflC', hReady.hPfl]; exact hCapEq'

/-- **P7 Full Agave `SanitizedTx` Withdrawal Liveness (`p7_sanitized_withdraw_tx_exists`)**
    directly via `LeanSVM.Verify.ChainLiveness.sanitized_singleIx_liveness`! -/
theorem p7_sanitized_withdraw_tx_exists
    {verifySig : Ed25519Verifier} {msgBytes sig : ByteArray}
    {c : Chain} {progId dexKey pKey u destTokKey mintKey vaultKey : Pubkey}
    {trailMktKeys : List Pubkey} {amount : UInt64} {dexAcct pflAcct destTok mintAcct vaultTok : ChainAcct}
    (hReady : ChainWithdrawReady c progId dexKey pKey u destTokKey mintKey vaultKey trailMktKeys amount dexAcct pflAcct destTok mintAcct vaultTok)
    (hProgFresh : progId ∉ (dexKey :: pKey :: u :: destTokKey :: mintKey :: vaultKey :: splTokenProgId :: trailMktKeys))
    (hSig : verifySig u msgBytes sig) :
    ∃ (msg : SolanaMessage) (cix : CompiledIx),
      SanitizedTx verifySig msgBytes c msg [sig] ∧
      msg.instructions = [cix] ∧
      msgSigners msg = [u] ∧
      ixProgramId msg cix = progId ∧
      toTxAccMetas msg cix = withdrawMetas dexKey pKey u destTokKey mintKey vaultKey trailMktKeys ∧
      cix.data = withdrawIx amount ∧
      (∃ sPost, Program.dispatch ACC_MEM_LO
        (serializeTx c (toTxAccMetas msg cix) (msgSigners msg) cix.data (ixProgramId msg cix)) = .ok () sPost) ∧
      let c' := executeChainTxn c (ixProgramId msg cix) Program.dispatch (toTxAccMetas msg cix) (msgSigners msg) cix.data
      chainPflCapital c' pKey = chainPflCapital c pKey - amount ∧
      (∃ destA', c'.accts destTokKey = some destA' ∧ destA'.splAmount = destTok.splAmount + amount) ∧
      (∃ vaultA', c'.accts vaultKey = some vaultA' ∧ vaultA'.splAmount = vaultTok.splAmount - amount) := by
  let metas := withdrawMetas dexKey pKey u destTokKey mintKey vaultKey trailMktKeys
  have hMetaKeys : metas.map TxAccMeta.key = dexKey :: pKey :: u :: destTokKey :: mintKey :: vaultKey :: splTokenProgId :: trailMktKeys := by
    simp [metas, withdrawMetas, List.map_map, Function.comp_def]
  have hMLen : metas.length = 7 + trailMktKeys.length := by simp [metas, withdrawMetas]; omega
  obtain ⟨_, ⟨sPost, hDispOk⟩, hCap, hDest, hVault⟩ := p7_chain_withdraw_tx_exists hReady
  obtain ⟨msg, cix, hSan, hIxs, hSigners, hPid, hMetas, hData, hDispSan, _⟩ :=
    sanitized_singleIx_liveness (verifySig := verifySig) (msgBytes := msgBytes) (sig := sig)
      (c := c) (progId := progId) (u := u) (entrypoint := Program.dispatch)
      (metas := metas) (ixData := withdrawIx amount) (sPost := sPost)
      (by rw [hMetaKeys]; exact hReady.keysNodup)
      (by rw [hMetaKeys]; exact hProgFresh)
      (fun h => hProgFresh (by simp [h]))
      (by have := hReady.trailLenLe; have : MAX_TX_ACCOUNTS = 255 := rfl; omega)
      (by change 9 ≤ PACKET_DATA_SIZE; decide)
      hReady.dataBounded hSig hDispOk
  exact ⟨msg, cix, hSan, hIxs, hSigners, hPid, hMetas, hData, ⟨sPost, hDispSan⟩,
    by rw [hMetas, hSigners, hPid, hData]; exact hCap,
    by rw [hMetas, hSigners, hPid, hData]; exact hDest,
    by rw [hMetas, hSigners, hPid, hData]; exact hVault⟩

/-! ===========================================================================
    SECTION 5: P8 BOUNDED OUTAGE EXIT (`Op 14 → k × Op 15 → Op 16 → Op 17 → Op 7`)
               & 4c CROSS-MARKET NONINTERFERENCE (Compact 400 B `MktOff`)
    =========================================================================== -/

private theorem dispatch_eq_of_op {input : Ptr} {s : SvmState}
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hIx : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hLen : ix.len ≥ 1) :
    (s.readU8 ix.ptr = IxOp.startWindDown → Program.dispatch input s = Program.handleStartWindDown input s) ∧
    (s.readU8 ix.ptr = IxOp.forceClosePair → Program.dispatch input s = Program.handleForceClosePair input s) ∧
    (s.readU8 ix.ptr = IxOp.resolveMarket → Program.dispatch input s = Program.handleResolveMarket input s) ∧
    (s.readU8 ix.ptr = IxOp.claimResolved → Program.dispatch input s = Program.handleClaimResolved input s) := by
  have hStep : ∀ (op : UInt8), s.readU8 ix.ptr = op →
      Program.dispatch input s =
        (if op == IxOp.initDex                  then Program.handleInitDex input
         else if op == IxOp.createMarket        then Program.handleCreateMarket input
         else if op == IxOp.updateOracle        then Program.handleUpdateOracle input
         else if op == IxOp.initPortfolio       then Program.handleInitPortfolio input
         else if op == IxOp.depositCollateral   then Program.handleDepositCollateral input
         else if op == IxOp.withdrawCollateral  then Program.handleWithdrawCollateral input
         else if op == IxOp.depositInsurance    then Program.handleDepositInsurance input
         else if op == IxOp.withdrawInsurance   then Program.handleWithdrawInsurance input
         else if op == IxOp.refreshLeg          then Program.handleRefreshLeg input
         else if op == IxOp.trade               then Program.handleTrade input
         else if op == IxOp.liquidate           then Program.handleLiquidate input
         else if op == IxOp.clearDeadLeg        then Program.handleClearDeadLeg input
         else if op == IxOp.startWindDown       then Program.handleStartWindDown input
         else if op == IxOp.forceClosePair      then Program.handleForceClosePair input
         else if op == IxOp.resolveMarket       then Program.handleResolveMarket input
         else if op == IxOp.claimResolved       then Program.handleClaimResolved input
         else if op == IxOp.tombstoneMarket     then Program.handleTombstoneMarket input
         else if op == IxOp.closeAccount        then Program.handleCloseAccount input
         else if op == IxOp.claimReward         then Program.handleClaimReward input
         else if op == IxOp.setPortfolioMatcher then Program.handleSetPortfolioMatcher input
         else if op == IxOp.tradeWithMatcher    then Program.handleTradeWithMatcher input
         else SolanaM.fail PErr.invalidInstruction) s := by
    intro op hOp
    unfold Program.dispatch
    dsimp only [Bind.bind, SolanaM.bind]
    rw [hIx]; dsimp only
    have hReq : SolanaM.require (ix.len >= 1) Err.invalidInstructionData s = .ok () s := by
      unfold SolanaM.require; simp [hLen]; rfl
    rw [hReq]; dsimp only
    have hLd : loadU8 ix.ptr 0 s = .ok op s := by
      unfold loadU8 rawLoadU8; rw [u64_add_0, hOp]
    rw [hLd]
  exact ⟨fun h => by rw [hStep _ h]; rfl,
         fun h => by rw [hStep _ h]; rfl,
         fun h => by rw [hStep _ h]; rfl,
         fun h => by rw [hStep _ h]; rfl⟩

/-- Unified constructive proof for compiled `Program.handleStartWindDown` under either
    permissionless wind-down trigger: stale oracle (`age > maxStaleness`) OR `deficitMode ≠ 0` (`S8`). -/
private theorem op14_startWindDown_core {input : Ptr} {s : SvmState}
    {mkt caller : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse   : parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s)
    (hSig     : s.readU8 (caller + ABI.accIsSignerOffset) ≠ 0)
    (hWrt     : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hOwn     : accOwner s mkt = readPubkey s progId)
    (hLen     : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMag     : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hActive  : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE)
    (hSpLo    : 40 ≤ s.stackSp.toNat)
    (hSpHi    : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpNe    : s.stackSp - 40 ≠ 0)
    (hMktHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hMktNW   : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hTrigger : (s.slot ≥ s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) ∧
                 s.slot - s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) >
                   s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)) ∨
                s.readU8 (AccountView.dataPtr mkt + MktOff.deficitMode) ≠ 0) :
    ∃ s', Program.handleStartWindDown input s = .ok () s' ∧
          s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) = s.slot := by
  rcases getClockSlot_succeeds s hSpLo hSpNe with ⟨sClk, hClkLean, _, _⟩
  have hClk : Program.getClockSlot s = .ok s.slot sClk := (prog_getClockSlot_ok_iff_leanSVM s.slot s sClk).mpr hClkLean
  have hClkOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sClk.mem x = s.mem x :=
    prog_getClockSlot_stack_frame s.slot s sClk hSpLo hSpHi hSpNe hClk
  have hMktClk64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sClk.readU64 (AccountView.dataPtr mkt + o) = s.readU64 (AccountView.dataPtr mkt + o) := fun o ho => by
    have ha := u64_add_toNat_noWrap (a := AccountView.dataPtr mkt) (b := o) (by omega)
    exact readU64_of_eqHi hClkOut (by omega) (by omega)
  have hMktClk8 : ∀ o : UInt64, o.toNat < MktOff.size.toNat →
      sClk.readU8 (AccountView.dataPtr mkt + o) = s.readU8 (AccountView.dataPtr mkt + o) := fun o ho => by
    have ha := u64_add_toNat_noWrap (a := AccountView.dataPtr mkt) (b := o) (by omega)
    exact hClkOut _ (by omega)
  have hLastEq := hMktClk64 MktOff.lastOracleSlot (by decide)
  have hMaxEq  := hMktClk64 MktOff.maxStaleness (by decide)
  have hDefEq  := hMktClk8  MktOff.deficitMode (by decide)
  let s1 := sClk.writeU8 (AccountView.dataPtr mkt + MktOff.status) STATUS_WINDDOWN
  let s2 := s1.writeU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) s.slot
  refine ⟨s2, ?_, ?_, SvmState.readU64_writeU64_same s1 _ _⟩
  · unfold Program.handleStartWindDown
    refine step_ok hParse (step_ok ((prog_requireSigner_ok_iff caller s s).mpr ⟨hSig, rfl⟩)
      (step_ok ((prog_requireWritable_ok_iff mkt s s).mpr ⟨hWrt, rfl⟩)
      (step_ok ((prog_checkOwnedMagic_ok_iff mkt progId MktOff.size MAGIC_MARKET s s).mpr ⟨hOwn, hLen, hMag, rfl⟩)
      (step_ld8 (step_req (beq_iff_eq.mpr hActive) (step_ok hClk (step_ld64 (step_ld64 (step_ld8 (step_req ?_
        (step_st8 ((storeU64_ok_iff ..).mpr rfl))))))))))))
    rw [hLastEq, hMaxEq, hDefEq]
    rcases hTrigger with ⟨hGeLast, hStale⟩ | hDeficit
    · simp [hGeLast, hStale]
    · simp [bne_iff_ne.mpr hDeficit]
  · have hMktSz : MktOff.size.toNat = 400 := rfl
    have hStOff : MktOff.status.toNat = 4 := rfl; have hWdOff : MktOff.windDownSlot.toNat = 96 := rfl
    have h1 := u64_add_toNat_noWrap (a := AccountView.dataPtr mkt) (b := MktOff.status) (by omega)
    have h2 := u64_add_toNat_noWrap (a := AccountView.dataPtr mkt) (b := MktOff.windDownSlot) (by omega)
    have hDisj : ¬ inSpan (AccountView.dataPtr mkt + MktOff.windDownSlot) 8 (AccountView.dataPtr mkt + MktOff.status) := by
      unfold inSpan; omega
    change (s1.writeU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) s.slot).mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN
    rw [mem_writeU64_outside_span s1 _ _ _ (by omega) hDisj]; simp [s1, SvmState.writeU8]

/-- **Stage 1 (`op14_startWindDown_succeeds` — Constructive on Compiled `Program.handleStartWindDown`)**:
    Whenever an active market's oracle is stale (`s.slot - mkt.lastOracleSlot > mkt.maxStaleness`),
    executing compiled `Program.handleStartWindDown input s` on compact `400 B` `MktOff`
    **UNCONDITIONALLY SUCCEEDS** (100% permissionless — any caller may sign!), transitioning:
      - `mkt.status := STATUS_WINDDOWN` (offset 4),
      - `mkt.windDownSlot := s.slot` (offset 96)! -/
theorem op14_startWindDown_succeeds {input : Ptr} {s : SvmState}
    {mkt caller : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse  : parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s)
    (hSig    : s.readU8 (caller + ABI.accIsSignerOffset) ≠ 0)
    (hWrt    : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hOwn    : accOwner s mkt = readPubkey s progId)
    (hLen    : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMag    : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hActive : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE)
    (hSpLo   : 40 ≤ s.stackSp.toNat)
    (hSpHi   : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpNe   : s.stackSp - 40 ≠ 0)
    (hMktHi  : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hMktNW  : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hGeLast : s.slot ≥ s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot))
    (hStale  : s.slot - s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) >
               s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)) :
    ∃ s', Program.handleStartWindDown input s = .ok () s' ∧
          s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) = s.slot :=
  op14_startWindDown_core hParse hSig hWrt hOwn hLen hMag hActive hSpLo hSpHi hSpNe hMktHi hMktNW
    (Or.inl ⟨hGeLast, hStale⟩)

/-- **Gap 8 / S8 (`op14_startWindDown_deficitMode_succeeds` — Constructive Single-Tx Liveness on Compiled `Program.handleStartWindDown` & `Program.dispatch`)**:
    Whenever an active market has `deficitMode ≠ 0` (`STATUS_ACTIVE` + `deficitMode != 0`),
    executing compiled `Program.handleStartWindDown input s` (and `Program.dispatch input s` on
    `IxOp.startWindDown`) **UNCONDITIONALLY SUCCEEDS** (100% permissionless — any caller may sign!),
    with **ZERO** oracle-staleness requirement (succeeds even with a fresh oracle
    `s.slot = lastOracleSlot`, `age = 0`), transitioning:
      - `mkt.status := STATUS_WINDDOWN` (offset 4),
      - `mkt.windDownSlot := s.slot` (offset 96)! -/
theorem op14_startWindDown_deficitMode_succeeds {input : Ptr} {s : SvmState}
    {mkt caller : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse   : parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s)
    (hSig     : s.readU8 (caller + ABI.accIsSignerOffset) ≠ 0)
    (hWrt     : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hOwn     : accOwner s mkt = readPubkey s progId)
    (hLen     : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMag     : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hActive  : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE)
    (hSpLo    : 40 ≤ s.stackSp.toNat)
    (hSpHi    : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpNe    : s.stackSp - 40 ≠ 0)
    (hMktHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hMktNW   : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hDeficit : s.readU8 (AccountView.dataPtr mkt + MktOff.deficitMode) ≠ 0) :
    ∃ s', Program.handleStartWindDown input s = .ok () s' ∧
          (∀ n acc0, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
            ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.startWindDown → Program.dispatch input s = .ok () s') ∧
          s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) = s.slot := by
  obtain ⟨s', hOk, hSt, hWd⟩ :=
    op14_startWindDown_core hParse hSig hWrt hOwn hLen hMag hActive hSpLo hSpHi hSpNe hMktHi hMktNW
      (Or.inr hDeficit)
  exact ⟨s', hOk, fun _ _ hIx hIxLen hOp => by rw [(dispatch_eq_of_op hIx hIxLen).1 hOp]; exact hOk, hSt, hWd⟩

/-- Explicit fresh-oracle (`s.slot = lastOracleSlot`, `age = 0`) instantiation of
    `op14_startWindDown_deficitMode_succeeds` closing Gap 8 / S8. -/
theorem op14_startWindDown_deficitMode_freshOracle_succeeds {input : Ptr} {s : SvmState}
    {mkt caller : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse   : parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s)
    (hSig     : s.readU8 (caller + ABI.accIsSignerOffset) ≠ 0)
    (hWrt     : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hOwn     : accOwner s mkt = readPubkey s progId)
    (hLen     : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMag     : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hActive  : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE)
    (hSpLo    : 40 ≤ s.stackSp.toNat)
    (hSpHi    : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpNe    : s.stackSp - 40 ≠ 0)
    (hMktHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hMktNW   : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hFresh   : s.slot = s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot))
    (hDeficit : s.readU8 (AccountView.dataPtr mkt + MktOff.deficitMode) ≠ 0) :
    (if s.slot ≥ s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)
     then s.slot - s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) else 0) = 0 ∧
    ∃ s', Program.handleStartWindDown input s = .ok () s' ∧
          (∀ n acc0, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
            ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.startWindDown → Program.dispatch input s = .ok () s') ∧
          s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) = s.slot :=
  ⟨by rw [hFresh]; simp,
   op14_startWindDown_deficitMode_succeeds hParse hSig hWrt hOwn hLen hMag hActive hSpLo hSpHi hSpNe hMktHi hMktNW hDeficit⟩

/-! ### Stage 2 Helpers: Exact OI-Field Preservation Across `handleForceClosePair` Subroutines -/

private def inOiFields (mData x : UInt64) : Prop :=
  inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x

private def PreservesOi (mData : Ptr) (cost : Nat) (s s' : SvmState) : Prop :=
  s'.stackSp.toNat ≤ s.stackSp.toNat ∧
  s.stackSp.toNat ≤ s'.stackSp.toNat + cost ∧
  ∀ x, inOiFields mData x → s'.mem x = s.mem x

private theorem PreservesOi.refl (mData : Ptr) (s : SvmState) : PreservesOi mData 0 s s :=
  ⟨Nat.le_refl _, by omega, fun _ _ => rfl⟩

private theorem PreservesOi.weaken {mData : Ptr} {c1 c2 : Nat} {s s' : SvmState}
    (h : PreservesOi mData c1 s s') (hle : c1 ≤ c2) : PreservesOi mData c2 s s' :=
  ⟨h.1, by have := h.2.1; omega, h.2.2⟩

private theorem PreservesOi.trans {mData : Ptr} {c1 c2 : Nat} {s0 s1 s2 : SvmState}
    (h1 : PreservesOi mData c1 s0 s1) (h2 : PreservesOi mData c2 s1 s2) :
    PreservesOi mData (c1 + c2) s0 s2 :=
  ⟨Nat.le_trans h2.1 h1.1, by have := h1.2.1; have := h2.2.1; omega, fun x hx => (h2.2.2 x hx).trans (h1.2.2 x hx)⟩

private theorem PreservesOi.readU64_oiLong {mData : Ptr} {cost : Nat} {s s' : SvmState}
    (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (h : PreservesOi mData cost s s') :
    s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) := by
  have : MktOff.oiLong.toNat = 208 := rfl; have : MktOff.size.toNat = 400 := rfl
  have ha := u64_add_toNat_noWrap (a := mData) (b := MktOff.oiLong) (by omega)
  exact readU64_eq_of_memEqRange (by omega) (fun x hx => h.2.2 x (Or.inl hx))

private theorem PreservesOi.readU64_oiShort {mData : Ptr} {cost : Nat} {s s' : SvmState}
    (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (h : PreservesOi mData cost s s') :
    s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) := by
  have : MktOff.oiShort.toNat = 216 := rfl; have : MktOff.size.toNat = 400 := rfl
  have ha := u64_add_toNat_noWrap (a := mData) (b := MktOff.oiShort) (by omega)
  exact readU64_eq_of_memEqRange (by omega) (fun x hx => h.2.2 x (Or.inr hx))

private theorem inOiFields_bounds {mData x : UInt64}
    (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hx : inOiFields mData x) :
    mData.toNat + 208 ≤ x.toNat ∧ x.toNat < mData.toNat + 224 := by
  have : MktOff.size.toNat = 400 := rfl; have : MktOff.oiLong.toNat = 208 := rfl
  have : MktOff.oiShort.toNat = 216 := rfl; have : (8 : UInt64).toNat = 8 := rfl
  have := u64_add_toNat_noWrap (a := mData) (b := MktOff.oiLong) (by omega)
  have := u64_add_toNat_noWrap (a := mData) (b := MktOff.oiShort) (by omega)
  rcases hx with h | h <;> (have := h.1; have := h.2; omega)

private theorem PreservesOi.of_stack_only {mData : Ptr} {cost : Nat} {s s' : SvmState}
    (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hSpLe : s'.stackSp.toNat ≤ s.stackSp.toNat) (hSpCost : s.stackSp.toNat ≤ s'.stackSp.toNat + cost)
    (hOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) :
    PreservesOi mData cost s s' :=
  ⟨hSpLe, hSpCost, fun x hx => hOut x (by have := inOiFields_bounds hMktNW hx; omega)⟩

private theorem PreservesOi.of_mulDiv_frame {mData : Ptr} {s s' : SvmState}
    (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hsp : s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8)
    (hmem : ∀ x, x < s.stackSp - 8 ∨ s.stackSp ≤ x → s'.mem x = s.mem x) :
    PreservesOi mData 8 s s' := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hBounds : s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 := by
    rcases hsp with heq | heq
    · rw [heq]; exact ⟨Nat.le_refl _, by omega⟩
    · rw [heq, u64_sub_toNat_noWrap (by omega), h8]; exact ⟨by omega, by omega⟩
  exact PreservesOi.of_stack_only hMktHi hMktNW hBounds.1 hBounds.2
    (fun x hx => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))))

private theorem PreservesOi.of_writeU8_outside {mData p : Ptr} {v : UInt8} {s : SvmState}
    (hNot : ∀ x, inOiFields mData x → x ≠ p) : PreservesOi mData 0 s (s.writeU8 p v) :=
  ⟨Nat.le_refl _, Nat.le_add_right _ _, fun x hx => by unfold SvmState.writeU8; simp [hNot x hx]⟩

private theorem PreservesOi.of_writeU64_outside {mData p : Ptr} {v : UInt64} {s : SvmState}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hNot : ∀ x, inOiFields mData x → ¬ inSpan p 8 x) :
    PreservesOi mData 0 s (s.writeU64 p v) :=
  ⟨Nat.le_refl _, Nat.le_add_right _ _, fun x hx => mem_writeU64_outside_span s p x v hNW (hNot x hx)⟩

private def WritesOiSafe (mData : Ptr) (cost : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r s', cost ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
    m s = .ok r s' → PreservesOi mData cost s s'

private theorem WritesOiSafe.pure {mData : Ptr} {α : Type} (a : α) :
    WritesOiSafe mData 0 (Pure.pure a : SolanaM α) := fun s _ _ _ _ h => by cases h; exact PreservesOi.refl mData s

private theorem WritesOiSafe.fail {mData : Ptr} {α : Type} (e : UInt64) :
    WritesOiSafe mData 0 (SolanaM.fail e : SolanaM α) := fun _ _ _ _ _ h => by cases h

private theorem WritesOiSafe.weaken {mData : Ptr} {c1 c2 : Nat} {α : Type} {m : SolanaM α}
    (h : WritesOiSafe mData c1 m) (hle : c1 ≤ c2) : WritesOiSafe mData c2 m :=
  fun s r s' hlo hhi hok => (h s r s' (by omega) hhi hok).weaken hle

private theorem WritesOiSafe.bind {mData : Ptr} {c1 c2 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : WritesOiSafe mData c1 m) (hf : ∀ a, WritesOiSafe mData c2 (f a)) :
    WritesOiSafe mData (c1 + c2) (m >>= f) := fun s r s' hlo hhi hok => by
  rcases (do_bind_ok_iff ..).mp hok with ⟨a, s1, h1, h2⟩
  have hp1 := hm s a s1 (by omega) hhi h1
  exact hp1.trans (hf a s1 r s' (by have := hp1.2.1; omega) (Nat.le_trans hp1.1 hhi) h2)

private theorem WritesOiSafe.bind0 {mData : Ptr} {c : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : WritesOiSafe mData 0 m) (hf : ∀ a, WritesOiSafe mData c (f a)) : WritesOiSafe mData c (m >>= f) := by
  simpa using WritesOiSafe.bind hm hf

private theorem WritesOiSafe.ite {mData : Ptr} {c : Nat} {α : Type} (p : Prop) [Decidable p] {m1 m2 : SolanaM α}
    (h1 : p → WritesOiSafe mData c m1) (h2 : ¬ p → WritesOiSafe mData c m2) :
    WritesOiSafe mData c (if p then m1 else m2) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]; exact h1 hp
  · simp only [hp, ↓reduceIte]; exact h2 hp

private theorem WritesOiSafe.iteBind0 {mData : Ptr} {c : Nat} {α : Type} (p : Prop) [Decidable p]
    {m : SolanaM Unit} {k : Unit → SolanaM α}
    (hm : p → WritesOiSafe mData 0 m) (hk : ∀ u, WritesOiSafe mData c (k u)) :
    WritesOiSafe mData c (if p then m >>= k else k ()) :=
  WritesOiSafe.ite p (fun hp => WritesOiSafe.bind0 (hm hp) hk) (fun _ => hk ())

private theorem WritesOiSafe.iteBind0₂ {mData : Ptr} {c : Nat} {α : Type} (p : Prop) [Decidable p]
    {m1 m2 : SolanaM Unit} {k : Unit → SolanaM α}
    (hm1 : p → WritesOiSafe mData 0 m1) (hm2 : p → WritesOiSafe mData 0 m2)
    (hk : ∀ u, WritesOiSafe mData c (k u)) :
    WritesOiSafe mData c (if p then m1 >>= fun _ => m2 >>= k else k ()) :=
  WritesOiSafe.ite p (fun hp => WritesOiSafe.bind0 (hm1 hp) fun _ => WritesOiSafe.bind0 (hm2 hp) hk) (fun _ => hk ())

private theorem WritesOiSafe.of_pure {mData : Ptr} {α : Type} {m : SolanaM α} (hp : PureM m) :
    WritesOiSafe mData 0 m := fun s _ _ _ _ h => by rw [hp _ _ _ h]; exact PreservesOi.refl mData s

private theorem WritesOiSafe.require {mData : Ptr} (c : Bool) (e : UInt64) :
    WritesOiSafe mData 0 (SolanaM.require c e) := fun s _ _ _ _ h => by
  unfold SolanaM.require at h; split at h <;> cases h; exact PreservesOi.refl mData s

private theorem WritesOiSafe.log64 {mData : Ptr} (a b c d e : UInt64) :
    WritesOiSafe mData 0 (LeanSVM.log64 a b c d e) := fun s _ _ _ _ h => by
  unfold LeanSVM.log64 sysLog64 at h; cases h; exact PreservesOi.refl mData s

private theorem WritesOiSafe.mulDiv64 {mData : Ptr} (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat)
    (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (a b d : UInt64) :
    WritesOiSafe mData 8 (Math.mulDiv64 a b d) := fun _ _ _ hlo hhi hok =>
  let ⟨_, _, hsp, hmem⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hlo hok
  PreservesOi.of_mulDiv_frame hMktHi hMktNW hlo hhi hsp hmem

private theorem WritesOiSafe.mulDiv64Ceil {mData : Ptr} (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat)
    (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (a b d : UInt64) :
    WritesOiSafe mData 8 (Math.mulDiv64Ceil a b d) := fun _ _ _ hlo hhi hok =>
  let ⟨_, _, hsp, hmem⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hlo hok
  PreservesOi.of_mulDiv_frame hMktHi hMktNW hlo hhi hsp hmem

private theorem WritesOiSafe.storeU64_mkt {mData : Ptr} (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (off v : UInt64) (ho : off.toNat + 8 ≤ 400) (hne : off.toNat + 8 ≤ 208 ∨ 224 ≤ off.toNat) :
    WritesOiSafe mData 0 (storeU64 mData off v) := fun _ _ _ _ _ h => by
  rw [storeU64_ok_iff] at h; rw [h]; have : MktOff.size.toNat = 400 := rfl
  exact PreservesOi.of_writeU64_outside (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx hin => by
    have := inOiFields_bounds hMktNW hx; have := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
    have := hin.1; have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; rcases hne with h' | h' <;> omega

private theorem WritesOiSafe.storeU8_mkt {mData : Ptr} (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (off : UInt64) (v : UInt8) (ho : off.toNat + 1 ≤ 400) (hne : off.toNat < 208 ∨ 224 ≤ off.toNat) :
    WritesOiSafe mData 0 (storeU8 mData off v) := fun _ _ _ _ _ h => by
  rw [storeU8_ok_iff] at h; rw [h]; have : MktOff.size.toNat = 400 := rfl
  exact PreservesOi.of_writeU8_outside fun x hx heq => by
    subst heq; have := inOiFields_bounds hMktNW hx; have := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
    rcases hne with h' | h' <;> omega

private theorem WritesOiSafe.addU64At_mkt {mData : Ptr} (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (off d : UInt64) (ho : off.toNat + 8 ≤ 400) (hne : off.toNat + 8 ≤ 208 ∨ 224 ≤ off.toNat) :
    WritesOiSafe mData 0 (Program.addU64At mData off d) := fun s _ _ _ hhi h => by
  rcases (prog_addU64At_ok_iff ..).mp h with ⟨_, hs⟩; rw [hs]
  exact WritesOiSafe.storeU64_mkt hMktNW off _ ho hne s () _ (Nat.zero_le _) hhi rfl

private theorem WritesOiSafe.subU64At_mkt {mData : Ptr} (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (off d : UInt64) (ho : off.toNat + 8 ≤ 400) (hne : off.toNat + 8 ≤ 208 ∨ 224 ≤ off.toNat) :
    WritesOiSafe mData 0 (Program.subU64At mData off d) := fun s _ _ _ hhi h => by
  rcases (prog_subU64At_ok_iff ..).mp h with ⟨_, hs⟩; rw [hs]
  exact WritesOiSafe.storeU64_mkt hMktNW off _ ho hne s () _ (Nat.zero_le _) hhi rfl

private theorem WritesOiSafe.storeU64_disj {mData base len p : Ptr}
    (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hBNW : base.toNat + len.toNat < 2 ^ 64)
    (hDisj : spansDisjoint base len mData MktOff.size)
    (off v : UInt64) (hpLo : base.toNat ≤ p.toNat) (hpHi : p.toNat + off.toNat + 8 ≤ base.toNat + len.toNat) :
    WritesOiSafe mData 0 (storeU64 p off v) := fun _ _ _ _ _ h => by
  rw [storeU64_ok_iff] at h; rw [h]; have : MktOff.size.toNat = 400 := rfl; have : (8 : UInt64).toNat = 8 := rfl
  have ha := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
  exact PreservesOi.of_writeU64_outside (by omega) fun x hx hin => by
    have := inOiFields_bounds hMktNW hx; have := hin.1; have := hin.2; rcases hDisj with h' | h' <;> omega

private theorem WritesOiSafe.storeU8_disj {mData base len p : Ptr}
    (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hBNW : base.toNat + len.toNat < 2 ^ 64)
    (hDisj : spansDisjoint base len mData MktOff.size)
    (off : UInt64) (v : UInt8) (hpLo : base.toNat ≤ p.toNat) (hpHi : p.toNat + off.toNat + 1 ≤ base.toNat + len.toNat) :
    WritesOiSafe mData 0 (storeU8 p off v) := fun _ _ _ _ _ h => by
  rw [storeU8_ok_iff] at h; rw [h]; have : MktOff.size.toNat = 400 := rfl
  have ha := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
  exact PreservesOi.of_writeU8_outside fun x hx heq => by
    subst heq; have := inOiFields_bounds hMktNW hx; rcases hDisj with h' | h' <;> omega

private theorem WritesOiSafe.addU64At_disj {mData base len p : Ptr}
    (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hBNW : base.toNat + len.toNat < 2 ^ 64)
    (hDisj : spansDisjoint base len mData MktOff.size)
    (off d : UInt64) (hpLo : base.toNat ≤ p.toNat) (hpHi : p.toNat + off.toNat + 8 ≤ base.toNat + len.toNat) :
    WritesOiSafe mData 0 (Program.addU64At p off d) := fun s _ _ _ hhi h => by
  rcases (prog_addU64At_ok_iff ..).mp h with ⟨_, hs⟩; rw [hs]
  exact WritesOiSafe.storeU64_disj hMktNW hBNW hDisj off _ hpLo hpHi s () _ (Nat.zero_le _) hhi rfl

private theorem WritesOiSafe.subU64At_disj {mData base len p : Ptr}
    (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hBNW : base.toNat + len.toNat < 2 ^ 64)
    (hDisj : spansDisjoint base len mData MktOff.size)
    (off d : UInt64) (hpLo : base.toNat ≤ p.toNat) (hpHi : p.toNat + off.toNat + 8 ≤ base.toNat + len.toNat) :
    WritesOiSafe mData 0 (Program.subU64At p off d) := fun s _ _ _ hhi h => by
  rcases (prog_subU64At_ok_iff ..).mp h with ⟨_, hs⟩; rw [hs]
  exact WritesOiSafe.storeU64_disj hMktNW hBNW hDisj off _ hpLo hpHi s () _ (Nat.zero_le _) hhi rfl

private theorem legPtrAt_u64_eq (fData slotIdx : UInt64)
    (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSlot : slotIdx.toNat < 8) :
    (Program.legPtrAt fData slotIdx).toNat = fData.toNat + 144 + slotIdx.toNat * 104 := by
  simpa [UInt64.ofNat_toNat] using legPtrAt_toNat_le fData slotIdx.toNat (Nat.le_of_lt hFNW) hSlot

private theorem zeroWordsLoop_oiSafe {mData fData : Ptr}
    (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisj : spansDisjoint fData PflOff.size mData MktOff.size) :
    ∀ (n : Nat) (base off nWords : UInt64), nWords.toNat = n → fData.toNat ≤ base.toNat →
      base.toNat + off.toNat + n * 8 ≤ fData.toNat + PflOff.size.toNat →
      WritesOiSafe mData 0 (Program.zeroWordsLoop base off nWords) := by
  intro n; induction n with
  | zero =>
    intro base off nWords hn _ _
    have hz : nWords = 0 := UInt64.toNat_inj.mp (by rw [hn]; rfl)
    subst hz; unfold Program.zeroWordsLoop; simp only [beq_self_eq_true, ↓reduceDIte]; exact WritesOiSafe.pure ()
  | succ k ih =>
    intro base off nWords hn hLo hHi
    have hne : (nWords == 0) = false := beq_eq_false_iff_ne.mpr (fun hz => by subst hz; simp at hn)
    unfold Program.zeroWordsLoop; simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (nWords - 1).toNat = k := by rw [u64_sub_toNat_noWrap (by omega), hn, h1]; omega
    have hOff8 : (off + 8).toNat = off.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
    exact WritesOiSafe.bind0 (WritesOiSafe.storeU64_disj hMktNW hFNW hDisj off 0 hLo (by omega))
      (fun _ => ih base (off + 8) (nWords - 1) hSub hLo (by omega))

private theorem legEffectiveQty_oiSafe {mData lp : Ptr}
    (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) :
    WritesOiSafe mData 8 (Program.legEffectiveQty mData lp) := by
  unfold Program.legEffectiveQty
  exact WritesOiSafe.bind0 (.of_pure (PureM.loadU8 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure 0).weaken (by omega)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ => WritesOiSafe.mulDiv64 hMktHi hMktNW _ _ _

private theorem computeMarginWithFloor_oiSafe {mData eff markP bps fl : UInt64}
    (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) :
    WritesOiSafe mData 16 (Program.computeMarginWithFloor eff markP bps fl) := by
  unfold Program.computeMarginWithFloor Program.computeMarginReq
  refine WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure 0).weaken (by omega)) fun _ =>
    WritesOiSafe.bind (c1 := 16) (c2 := 0) ?_ (fun _ => WritesOiSafe.pure _)
  exact WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure 0).weaken (by omega)) fun _ =>
    WritesOiSafe.bind (WritesOiSafe.mulDiv64Ceil hMktHi hMktNW _ _ _) fun _ =>
    WritesOiSafe.mulDiv64Ceil hMktHi hMktNW _ _ _

private theorem syncLegMargins_oiSafe {mData fData slotIdx curSlot : UInt64}
    (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hDisjFM : spansDisjoint fData PflOff.size mData MktOff.size)
    (hSlot : slotIdx.toNat < 8) :
    WritesOiSafe mData 40 (Program.syncLegMargins mData fData slotIdx curSlot) := by
  have : PflOff.size.toNat = 976 := rfl; have hLpN := legPtrAt_u64_eq fData slotIdx hFNW hSlot
  have hStF : ∀ off v, off.toNat + 8 ≤ 976 → WritesOiSafe mData 0 (storeU64 fData off v) :=
    fun off v ho => WritesOiSafe.storeU64_disj hMktNW hFNW hDisjFM off v (Nat.le_refl _) (by omega)
  have hAddF : ∀ off d, off.toNat + 8 ≤ 976 → WritesOiSafe mData 0 (Program.addU64At fData off d) :=
    fun off d ho => WritesOiSafe.addU64At_disj hMktNW hFNW hDisjFM off d (Nat.le_refl _) (by omega)
  have hSubF : ∀ off d, off.toNat + 8 ≤ 976 → WritesOiSafe mData 0 (Program.subU64At fData off d) :=
    fun off d ho => WritesOiSafe.subU64At_disj hMktNW hFNW hDisjFM off d (Nat.le_refl _) (by omega)
  have hStL : ∀ off v, off.toNat + 8 ≤ 104 → WritesOiSafe mData 0 (storeU64 (Program.legPtrAt fData slotIdx) off v) :=
    fun off v ho => WritesOiSafe.storeU64_disj hMktNW hFNW hDisjFM off v (by omega) (by omega)
  have hStL8 : ∀ off v, off.toNat + 1 ≤ 104 → WritesOiSafe mData 0 (storeU8 (Program.legPtrAt fData slotIdx) off v) :=
    fun off v ho => WritesOiSafe.storeU8_disj hMktNW hFNW hDisjFM off v (by omega) (by omega)
  unfold Program.syncLegMargins
  exact WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU8 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind (c1 := 8) (c2 := 32) (legEffectiveQty_oiSafe hMktHi hMktNW) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind (c1 := 16) (c2 := 16) (computeMarginWithFloor_oiSafe hMktHi hMktNW) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind (c1 := 16) (c2 := 0) (computeMarginWithFloor_oiSafe hMktHi hMktNW) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.checkedAdd64 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.checkedAdd64 _ _)) fun _ =>
    WritesOiSafe.bind0 (hStF PflOff.totalMm _ (by decide)) fun _ =>
    WritesOiSafe.bind0 (hStF PflOff.totalIm _ (by decide)) fun _ =>
    WritesOiSafe.bind0 (hStL LegOff.cachedMm _ (by decide)) fun _ =>
    WritesOiSafe.bind0 (hStL LegOff.cachedIm _ (by decide)) fun _ =>
    WritesOiSafe.bind0 (hStL LegOff.lastRefreshSlot _ (by decide)) fun _ =>
    WritesOiSafe.bind0 (hStL8 LegOff.bankruptMark _ (by decide)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind0 (hStL8 LegOff.postOracle _ (by decide)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.ite _
      (fun _ => WritesOiSafe.bind0 (hStL LegOff.lockedMm _ (by decide)) fun _ =>
                WritesOiSafe.bind0 (hSubF PflOff.totalLockedMm _ (by decide)) fun _ => hAddF PflOff.capital _ (by decide))
      (fun _ => WritesOiSafe.ite _
        (fun _ => WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
                  WritesOiSafe.ite _
                    (fun _ => WritesOiSafe.bind0 (hStF PflOff.capital _ (by decide)) fun _ =>
                              WritesOiSafe.bind0 (hAddF PflOff.totalLockedMm _ (by decide)) fun _ => hStL LegOff.lockedMm _ (by decide))
                    (fun _ => WritesOiSafe.pure ()))
        (fun _ => WritesOiSafe.pure ()))

private theorem freeLegIfEmpty_oiSafe {mData fData slotIdx : UInt64}
    (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjFM : spansDisjoint fData PflOff.size mData MktOff.size) (hSlot : slotIdx.toNat < 8) :
    WritesOiSafe mData 0 (Program.freeLegIfEmpty fData slotIdx) := by
  have : PflOff.size.toNat = 976 := rfl; have hLpN := legPtrAt_u64_eq fData slotIdx hFNW hSlot
  unfold Program.freeLegIfEmpty
  exact WritesOiSafe.bind0 (.of_pure (PureM.loadU8 _ _)) fun _ =>
    WritesOiSafe.ite _ (fun _ =>
      WritesOiSafe.bind0 (.of_pure (PureM.loadU8 _ _)) fun _ =>
      WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
      WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
      WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
      WritesOiSafe.ite _ (fun _ =>
        WritesOiSafe.bind0 (zeroWordsLoop_oiSafe hMktNW hFNW hDisjFM 13 _ 0 (PflOff.legStride >>> 3) (by decide)
          (by omega) (by have : (0 : UInt64).toNat = 0 := rfl; omega)) fun _ =>
        WritesOiSafe.bind0 (.of_pure (PureM.loadU8 _ _)) fun _ =>
        WritesOiSafe.storeU8_disj hMktNW hFNW hDisjFM PflOff.legCount _ (Nat.le_refl _) (by have : PflOff.legCount.toNat = 4 := rfl; omega))
      (fun _ => WritesOiSafe.pure ())) (fun _ => WritesOiSafe.pure ())

private theorem settleFirewallLoss_oiSafe {dData mData fData slotIdx p l : UInt64} {allowBankrupt : Bool}
    (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64)
    (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjFM : spansDisjoint fData PflOff.size mData MktOff.size) (hSlot : slotIdx.toNat < 8) :
    WritesOiSafe mData 0 (Program.settleFirewallLoss dData mData fData (Program.legPtrAt fData slotIdx) p l allowBankrupt) := by
  have : DexOff.size.toNat = 128 := rfl; have : PflOff.size.toNat = 976 := rfl
  have hLpN := legPtrAt_u64_eq fData slotIdx hFNW hSlot
  have : PflOff.capital.toNat = 88 := rfl; have : PflOff.totalLockedMm.toNat = 16 := rfl
  have : LegOff.lockedMm.toNat = 96 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl
  have : DexOff.totalInsurance.toNat = 104 := rfl; have : DexOff.totalResidual.toNat = 112 := rfl
  have hCred : ∀ capDeb, WritesOiSafe mData 0 (Program.creditMarketFromLoser dData mData capDeb) := fun _ => by
    unfold Program.creditMarketFromLoser
    have hToR : ∀ toR, WritesOiSafe mData 0 (if toR > 0 then do
        Program.addU64At mData MktOff.realizedPool toR
        Program.addU64At dData DexOff.totalResidual toR
      else pure ()) := fun _ =>
      WritesOiSafe.ite _
        (fun _ => WritesOiSafe.bind0 (WritesOiSafe.addU64At_mkt hMktNW MktOff.realizedPool _ (by decide) (by decide)) fun _ =>
          WritesOiSafe.addU64At_disj hMktNW hDNW hDisjDM DexOff.totalResidual _ (Nat.le_refl _) (by omega))
        (fun _ => WritesOiSafe.pure ())
    exact WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
      WritesOiSafe.ite _
        (fun _ =>
          WritesOiSafe.bind0 (WritesOiSafe.subU64At_mkt hMktNW MktOff.insFronted _ (by decide) (by decide)) fun _ =>
          WritesOiSafe.bind0 (WritesOiSafe.addU64At_mkt hMktNW MktOff.insurance _ (by decide) (by decide)) fun _ =>
          WritesOiSafe.bind0 (WritesOiSafe.addU64At_disj hMktNW hDNW hDisjDM DexOff.totalInsurance _ (Nat.le_refl _) (by omega)) fun _ =>
          hToR _)
        (fun _ => hToR _)
  have hWo : ∀ sf0, WritesOiSafe mData 0 (Program.writeOffShortfall mData sf0 allowBankrupt) := fun _ => by
    unfold Program.writeOffShortfall
    exact WritesOiSafe.ite _ (fun _ => WritesOiSafe.pure _) fun _ =>
      WritesOiSafe.ite _ (fun _ => WritesOiSafe.fail _) fun _ =>
      WritesOiSafe.bind0 (WritesOiSafe.storeU8_mkt hMktNW MktOff.deficitMode 1 (by decide) (by decide)) fun _ => WritesOiSafe.pure _
  unfold Program.settleFirewallLoss
  refine WritesOiSafe.iteBind0 _ (fun _ => WritesOiSafe.subU64At_mkt hMktNW MktOff.totalPosPnl _ (by decide) (by decide)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.iteBind0 _ (fun _ => WritesOiSafe.storeU64_disj hMktNW hFNW hDisjFM PflOff.capital _ (Nat.le_refl _) (by omega)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.iteBind0₂ _
      (fun _ => WritesOiSafe.storeU64_disj hMktNW hFNW hDisjFM LegOff.lockedMm _ (by omega) (by omega))
      (fun _ => WritesOiSafe.subU64At_disj hMktNW hFNW hDisjFM PflOff.totalLockedMm _ (Nat.le_refl _) (by omega)) fun _ =>
    WritesOiSafe.bind0 (hWo _) fun _ =>
    WritesOiSafe.iteBind0₂ _
      (fun _ => WritesOiSafe.subU64At_disj hMktNW hDNW hDisjDM DexOff.totalCapital _ (Nat.le_refl _) (by omega))
      (fun _ => hCred _) fun _ =>
    WritesOiSafe.pure _

private theorem realizeFrontedPnl_oiSafe {dData mData fData posPnl rPool totPnl availIns : UInt64}
    (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjFM : spansDisjoint fData PflOff.size mData MktOff.size) :
    WritesOiSafe mData 0 (Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns) := by
  have : DexOff.size.toNat = 128 := rfl; have : PflOff.size.toNat = 976 := rfl
  have : PflOff.capital.toNat = 88 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl
  have : DexOff.totalInsurance.toNat = 104 := rfl; have : DexOff.totalResidual.toNat = 112 := rfl
  unfold Program.realizeFrontedPnl
  have hFinish : WritesOiSafe mData 0 (do
      Program.addU64At fData PflOff.capital posPnl
      Program.addU64At dData DexOff.totalCapital posPnl
      Program.subU64At mData MktOff.totalPosPnl posPnl
      pure (0 : UInt64)) :=
    WritesOiSafe.bind0 (WritesOiSafe.addU64At_disj hMktNW hFNW hDisjFM PflOff.capital _ (Nat.le_refl _) (by omega)) fun _ =>
    WritesOiSafe.bind0 (WritesOiSafe.addU64At_disj hMktNW hDNW hDisjDM DexOff.totalCapital _ (Nat.le_refl _) (by omega)) fun _ =>
    WritesOiSafe.bind0 (WritesOiSafe.subU64At_mkt hMktNW MktOff.totalPosPnl _ (by decide) (by decide)) fun _ =>
    WritesOiSafe.pure _
  have hInsStep : ∀ fromIns, WritesOiSafe mData 0 (if fromIns > 0 then (do
      Program.subU64At mData MktOff.insurance fromIns
      Program.subU64At dData DexOff.totalInsurance fromIns
      Program.addU64At mData MktOff.insFronted fromIns
      Program.addU64At fData PflOff.capital posPnl
      Program.addU64At dData DexOff.totalCapital posPnl
      Program.subU64At mData MktOff.totalPosPnl posPnl
      pure (0 : UInt64)) else (do
      Program.addU64At fData PflOff.capital posPnl
      Program.addU64At dData DexOff.totalCapital posPnl
      Program.subU64At mData MktOff.totalPosPnl posPnl
      pure (0 : UInt64))) := fun _ =>
    WritesOiSafe.ite _
      (fun _ =>
        WritesOiSafe.bind0 (WritesOiSafe.subU64At_mkt hMktNW MktOff.insurance _ (by decide) (by decide)) fun _ =>
        WritesOiSafe.bind0 (WritesOiSafe.subU64At_disj hMktNW hDNW hDisjDM DexOff.totalInsurance _ (Nat.le_refl _) (by omega)) fun _ =>
        WritesOiSafe.bind0 (WritesOiSafe.addU64At_mkt hMktNW MktOff.insFronted _ (by decide) (by decide)) fun _ =>
        hFinish)
      (fun _ => hFinish)
  exact WritesOiSafe.bind0 (.of_pure (PureM.checkedAdd64 _ _)) fun _ =>
    WritesOiSafe.ite _
      (fun _ =>
        WritesOiSafe.iteBind0₂ _
          (fun _ => WritesOiSafe.subU64At_mkt hMktNW MktOff.realizedPool _ (by decide) (by decide))
          (fun _ => WritesOiSafe.subU64At_disj hMktNW hDNW hDisjDM DexOff.totalResidual _ (Nat.le_refl _) (by omega))
          (fun _ => hInsStep _))
      (fun _ => WritesOiSafe.pure _)

private theorem realizeWinnerPnl_oiSafe {dData mData fData p curSlot : UInt64} {forceHaircut : Bool}
    (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjFM : spansDisjoint fData PflOff.size mData MktOff.size) :
    WritesOiSafe mData 8 (Program.realizeWinnerPnl dData mData fData p curSlot forceHaircut) := by
  have : DexOff.size.toNat = 128 := rfl; have : PflOff.size.toNat = 976 := rfl
  have : PflOff.capital.toNat = 88 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; have : DexOff.totalResidual.toNat = 112 := rfl
  have hHc : ∀ a b c, WritesOiSafe mData 8 (Program.haircutPayoutU64 a b c) := fun _ _ _ => by
    unfold Program.haircutPayoutU64
    exact WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure 0).weaken (by omega)) fun _ => WritesOiSafe.mulDiv64 hMktHi hMktNW _ _ _
  have hPay : ∀ pay (k : Unit → SolanaM UInt64), (∀ u, WritesOiSafe mData 0 (k u)) →
      WritesOiSafe mData 0 (if pay > 0 then (do
        Program.subU64At mData MktOff.realizedPool pay; Program.subU64At dData DexOff.totalResidual pay
        Program.addU64At fData PflOff.capital pay; let __r ← Program.addU64At dData DexOff.totalCapital pay; k __r) else k ()) :=
    fun _ _ hk => WritesOiSafe.ite _ (fun _ =>
      WritesOiSafe.bind0 (WritesOiSafe.subU64At_mkt hMktNW MktOff.realizedPool _ (by decide) (by decide)) fun _ =>
      WritesOiSafe.bind0 (WritesOiSafe.subU64At_disj hMktNW hDNW hDisjDM DexOff.totalResidual _ (Nat.le_refl _) (by omega)) fun _ =>
      WritesOiSafe.bind0 (WritesOiSafe.addU64At_disj hMktNW hFNW hDisjFM PflOff.capital _ (Nat.le_refl _) (by omega)) fun _ =>
      WritesOiSafe.bind0 (WritesOiSafe.addU64At_disj hMktNW hDNW hDisjDM DexOff.totalCapital _ (Nat.le_refl _) (by omega)) hk) (fun _ => hk ())
  unfold Program.realizeWinnerPnl
  exact WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure 0).weaken (by omega)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU8 _ _)) fun _ =>
    WritesOiSafe.ite _
      (fun _ => WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
        WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
        WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure _).weaken (by omega)) fun _ =>
        WritesOiSafe.bind (c1 := 8) (c2 := 0) (hHc _ _ _) fun pay =>
        hPay pay _ fun _ =>
          WritesOiSafe.bind0 (WritesOiSafe.subU64At_mkt hMktNW MktOff.totalPosPnl _ (by decide) (by decide)) fun _ =>
          WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
          WritesOiSafe.ite _ (fun _ => WritesOiSafe.bind0 (WritesOiSafe.storeU8_mkt hMktNW MktOff.deficitMode 0 (by decide) (by decide)) fun _ => WritesOiSafe.pure _)
            (fun _ => WritesOiSafe.pure _))
      (fun _ => WritesOiSafe.ite _
        (fun _ => WritesOiSafe.bind (c1 := 8) (c2 := 0) (hHc _ _ _) fun pay =>
          hPay pay _ fun _ => WritesOiSafe.bind0 (WritesOiSafe.subU64At_mkt hMktNW MktOff.totalPosPnl _ (by decide) (by decide)) fun _ => WritesOiSafe.pure _)
        (fun _ =>
          WritesOiSafe.bind0 (.of_pure (PureM.loadU16 _ _)) fun _ =>
          WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
          WritesOiSafe.bind0 (.of_pure (PureM.loadU8 _ _)) fun _ =>
          WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
          WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
          WritesOiSafe.ite _
            (fun _ =>
              WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
              WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
              WritesOiSafe.bind0 (.of_pure (PureM.checkedAdd64 _ _)) fun _ =>
              WritesOiSafe.ite _
                (fun _ => (WritesOiSafe.bind0 (WritesOiSafe.pure _) fun _ =>
                  realizeFrontedPnl_oiSafe hMktNW hDNW hFNW hDisjDM hDisjFM).weaken (by omega))
                (fun _ => WritesOiSafe.bind (c1 := 8) (c2 := 0) (WritesOiSafe.mulDiv64 hMktHi hMktNW _ _ _) fun _ =>
                  realizeFrontedPnl_oiSafe hMktNW hDNW hFNW hDisjDM hDisjFM))
            (fun _ => (WritesOiSafe.pure _).weaken (by omega))))

private theorem settleAndRefreshLeg_oiSafe {dData mData fData slotIdx curSlot : UInt64} {forceHaircut allowBankrupt : Bool}
    (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMktNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjFM : spansDisjoint fData PflOff.size mData MktOff.size) (hSlot : slotIdx.toNat < 8) :
    WritesOiSafe mData 56 (Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut allowBankrupt) := by
  have : PflOff.size.toNat = 976 := rfl; have hLpN := legPtrAt_u64_eq fData slotIdx hFNW hSlot
  have : LegOff.posPnl.toNat = 64 := rfl; have : LegOff.entryK.toNat = 56 := rfl
  have hAfter : ∀ (pp sf0 : UInt64), WritesOiSafe mData 48 (do
      let posPnl ← Program.realizeWinnerPnl dData mData fData pp curSlot forceHaircut
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl posPnl
      Program.syncLegMargins mData fData slotIdx curSlot; pure sf0) := fun _ sf0 =>
    WritesOiSafe.bind (c1 := 8) (c2 := 40) (realizeWinnerPnl_oiSafe hMktHi hMktNW hDNW hFNW hDisjDM hDisjFM) fun _ =>
    WritesOiSafe.bind0 (WritesOiSafe.storeU64_disj hMktNW hFNW hDisjFM LegOff.posPnl _ (by omega) (by omega)) fun _ =>
    WritesOiSafe.bind (c1 := 40) (c2 := 0) (syncLegMargins_oiSafe hMktHi hMktNW hFNW hDisjFM hSlot) fun _ => WritesOiSafe.pure sf0
  have hMulSat : ∀ a b d, WritesOiSafe mData 8 (Program.mulDiv64Sat a b d) := fun _ _ _ => by
    unfold Program.mulDiv64Sat; exact WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure _).weaken (by omega)) fun _ => WritesOiSafe.mulDiv64 hMktHi hMktNW _ _ _
  have hMulCeilSat : ∀ a b d, WritesOiSafe mData 8 (Program.mulDiv64CeilSat a b d) := fun _ _ _ => by
    unfold Program.mulDiv64CeilSat
    exact WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure _).weaken (by omega)) fun _ =>
      WritesOiSafe.bind (c1 := 8) (c2 := 0) (WritesOiSafe.mulDiv64 hMktHi hMktNW _ _ _) fun _ =>
      WritesOiSafe.ite _ (fun _ => WritesOiSafe.pure _) fun _ =>
      WritesOiSafe.ite _ (fun _ => WritesOiSafe.ite _ (fun _ => WritesOiSafe.pure _) fun _ => WritesOiSafe.pure _)
        (fun _ => WritesOiSafe.ite _ (fun _ => WritesOiSafe.pure _) fun _ => WritesOiSafe.pure _)
  have hCreditSat : ∀ pp g, WritesOiSafe mData 0 (Program.creditSatGain mData pp g) := fun _ _ => by
    unfold Program.creditSatGain
    exact WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
      WritesOiSafe.bind0 (WritesOiSafe.storeU64_mkt hMktNW MktOff.totalPosPnl _ (by decide) (by decide)) fun _ => WritesOiSafe.pure _
  unfold Program.settleAndRefreshLeg
  exact WritesOiSafe.bind0 (.of_pure (PureM.loadU8 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
    WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun posPnl0 =>
    WritesOiSafe.ite _
      (fun _ => WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun kSide =>
        WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ =>
        have hPostGL : ∀ (pp sf0 : UInt64), WritesOiSafe mData 48 (do
            storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK kSide
            let posPnl ← Program.realizeWinnerPnl dData mData fData pp curSlot forceHaircut
            storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl posPnl
            Program.syncLegMargins mData fData slotIdx curSlot; pure sf0) := fun pp sf0 =>
          WritesOiSafe.bind0 (WritesOiSafe.storeU64_disj hMktNW hFNW hDisjFM LegOff.entryK kSide (by omega) (by omega)) fun _ => hAfter pp sf0
        WritesOiSafe.ite _
          (fun _ => WritesOiSafe.bind (c1 := 8) (c2 := 48) (hMulSat _ _ _) fun _ =>
                    WritesOiSafe.bind0 (hCreditSat _ _) fun pp => hPostGL pp 0)
          (fun _ => WritesOiSafe.ite _
            (fun _ => WritesOiSafe.bind (c1 := 8) (c2 := 48) (hMulCeilSat _ _ _) fun _ =>
                      WritesOiSafe.bind0 (settleFirewallLoss_oiSafe hMktNW hDNW hFNW hDisjDM hDisjFM hSlot) fun ⟨pp', sf'⟩ =>
                      WritesOiSafe.ite _
                        (fun _ => WritesOiSafe.bind0 (WritesOiSafe.storeU64_mkt hMktNW MktOff.lastRampSlot _ (by decide) (by decide)) fun _ => hPostGL pp' sf')
                        (fun _ => hPostGL pp' sf'))
            (fun _ => (hPostGL posPnl0 0).weaken (by omega))))
      (fun _ => (hAfter posPnl0 0).weaken (by omega))

private theorem debitLegRaw_oiSafe {mData fData slotIdx rawSub curSlot : UInt64}
    (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMDataNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjFM : spansDisjoint fData PflOff.size mData MktOff.size)
    (hSlot : slotIdx.toNat < 8) :
    WritesOiSafe mData 40 (Program.debitLegRaw mData fData slotIdx rawSub curSlot) := by
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hLpN := legPtrAt_u64_eq fData slotIdx hFNW hSlot
  have : LegOff.rawBasis.toNat = 48 := rfl; have : LegOff.side.toNat = 1 := rfl
  unfold Program.debitLegRaw
  refine WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ => ?_
  refine WritesOiSafe.bind0 (WritesOiSafe.storeU64_disj hMDataNW hFNW hDisjFM LegOff.rawBasis _ (by omega) (by omega)) fun _ => ?_
  refine WritesOiSafe.iteBind0₂ _
    (fun _ => WritesOiSafe.storeU8_disj hMDataNW hFNW hDisjFM LegOff.side _ (by omega) (by omega))
    (fun _ => WritesOiSafe.subU64At_mkt hMDataNW MktOff.activeLegs 1 (by decide) (by decide)) fun _ => ?_
  exact syncLegMargins_oiSafe hMktHi hMDataNW hFNW hDisjFM hSlot

private theorem bilateralReduceCore_oi_progress
    {mData fLData fSData slotL slotS q redL redS curSlot : UInt64} {s s' : SvmState}
    (hSpLo : 96 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMktHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMDataNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFLNW : fLData.toNat + PflOff.size.toNat < 2 ^ 64) (hFSNW : fSData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjLM : spansDisjoint fLData PflOff.size mData MktOff.size)
    (hDisjSM : spansDisjoint fSData PflOff.size mData MktOff.size)
    (hSlotL : slotL.toNat < 8) (hSlotS : slotS.toNat < 8)
    (hOk : Program.bilateralReduceCore mData fLData fSData slotL slotS q redL redS curSlot false true s = .ok () s') :
    s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) - q ∧
    s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) - q ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat := by
  have hMktSz : MktOff.size.toNat = 400 := rfl
  unfold Program.bilateralReduceCore at hOk
  have k := peel_ld64 hOk; have k := peel_ld64 k; have k := peel_ld64 k; have k := peel_ld64 k
  have k := ((do_require_bind_ok ..).mp k).2
  have k := peel_ld64 k; have k := peel_ld64 k
  have k := ((do_require_bind_ok ..).mp k).2; have k := ((do_require_bind_ok ..).mp k).2
  have hAdlSafe : ∀ a b, WritesOiSafe mData 8 (Program.deriveAdlU64 a b) := fun _ _ => by
    unfold Program.deriveAdlU64
    exact WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure _).weaken (by omega)) fun _ => WritesOiSafe.mulDiv64 hMktHi hMDataNW _ _ _
  rcases (do_bind_ok_iff ..).mp k with ⟨adlL', sA1, hA1, k⟩
  have hPA1 := hAdlSafe _ _ s adlL' sA1 (by omega) hSpHi hA1
  rcases (do_bind_ok_iff ..).mp k with ⟨adlS', sA2, hA2, k⟩
  have hPA2 := hAdlSafe _ _ sA1 adlS' sA2 (by have := hPA1.2.1; omega) (Nat.le_trans hPA1.1 hSpHi) hA2
  have hPA := hPA1.trans hPA2
  simp only [Bool.false_eq_true, ↓reduceIte] at k
  rcases (do_bind_ok_iff ..).mp k with ⟨_, sW1, hW1, k⟩; rw [storeU64_ok_iff] at hW1; subst sW1
  rcases (do_bind_ok_iff ..).mp k with ⟨_, sW2, hW2, kTail⟩; rw [storeU64_ok_iff] at hW2; subst sW2
  let sAfterOi := (sA2.writeU64 (mData + MktOff.oiLong) (s.readU64 (mData + MktOff.oiLong) - q)).writeU64
    (mData + MktOff.oiShort) (s.readU64 (mData + MktOff.oiShort) - q)
  have hW2OiL : sAfterOi.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) - q := by
    have : MktOff.oiLong.toNat = 208 := rfl; have : MktOff.oiShort.toNat = 216 := rfl; have : (8 : UInt64).toNat = 8 := rfl
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.oiLong) (by omega)
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.oiShort) (by omega)
    have hEq := readU64_eq_of_memEqRange (a := mData + MktOff.oiLong) (s1 := sAfterOi)
      (s2 := sA2.writeU64 (mData + MktOff.oiLong) (s.readU64 (mData + MktOff.oiLong) - q))
      (by omega) (fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega))
    rw [hEq, SvmState.readU64_writeU64_same]
  have hW2OiS : sAfterOi.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) - q :=
    SvmState.readU64_writeU64_same _ _ _
  have hTailSafe : WritesOiSafe mData 80 (do
      storeU64 mData MktOff.rawBasisLong (s.readU64 (mData + MktOff.rawBasisLong) - redL)
      storeU64 mData MktOff.rawBasisShort (s.readU64 (mData + MktOff.rawBasisShort) - redS)
      storeU64 mData MktOff.adlLong adlL'
      storeU64 mData MktOff.adlShort adlS'
      Program.debitLegRaw mData fLData slotL redL curSlot
      Program.debitLegRaw mData fSData slotS redS curSlot
      if (s.readU64 (mData + MktOff.rawBasisLong) - redL == 0 &&
          s.readU64 (mData + MktOff.rawBasisShort) - redS == 0 &&
          (← loadU64 mData MktOff.totalPosPnl) == 0) = true then
        storeU8 mData MktOff.deficitMode 0) := by
    refine WritesOiSafe.bind0 (WritesOiSafe.storeU64_mkt hMDataNW MktOff.rawBasisLong _ (by decide) (by decide)) fun _ => ?_
    refine WritesOiSafe.bind0 (WritesOiSafe.storeU64_mkt hMDataNW MktOff.rawBasisShort _ (by decide) (by decide)) fun _ => ?_
    refine WritesOiSafe.bind0 (WritesOiSafe.storeU64_mkt hMDataNW MktOff.adlLong _ (by decide) (by decide)) fun _ => ?_
    refine WritesOiSafe.bind0 (WritesOiSafe.storeU64_mkt hMDataNW MktOff.adlShort _ (by decide) (by decide)) fun _ => ?_
    refine WritesOiSafe.bind (c1 := 40) (c2 := 40) (debitLegRaw_oiSafe hMktHi hMDataNW hFLNW hDisjLM hSlotL) fun _ => ?_
    refine WritesOiSafe.bind (c1 := 40) (c2 := 0) (debitLegRaw_oiSafe hMktHi hMDataNW hFSNW hDisjSM hSlotS) fun _ => ?_
    refine WritesOiSafe.bind0 (.of_pure (PureM.loadU64 _ _)) fun _ => ?_
    exact WritesOiSafe.ite _ (fun _ => WritesOiSafe.storeU8_mkt hMDataNW MktOff.deficitMode 0 (by decide) (by decide)) fun _ => WritesOiSafe.pure ()
  have hPost : PreservesOi mData 80 sAfterOi s' :=
    hTailSafe sAfterOi () s' (by have := hPA.2.1; change 80 ≤ sA2.stackSp.toNat; omega)
      (by change sA2.stackSp.toNat ≤ _; exact Nat.le_trans hPA.1 hSpHi) kTail
  exact ⟨(hPost.readU64_oiLong hMDataNW).trans hW2OiL,
    (hPost.readU64_oiShort hMDataNW).trans hW2OiS,
    Nat.le_trans hPost.1 hPA.1⟩

/-- **Stage 2 (`op15_forceClosePair_strict_progress` — Strict OI Decrease Directly on Compiled `Op 15`)**:
    On EVERY succeeding `Program.handleForceClosePair input s = .ok () s'` (with non-aliasing
    `(dex, mkt, pflL, pflS)`), there exists `q > 0` with `q ≤ oiLong` and `q ≤ oiShort` such that:
      - `s'.readU64 (mData + MktOff.oiLong)  = oiLong  - q` (strictly `< oiLong`), and
      - `s'.readU64 (mData + MktOff.oiShort) = oiShort - q` (strictly `< oiShort`)! -/
theorem op15_forceClosePair_strict_progress
    {input : Ptr} {s s' : SvmState}
    {dex mkt pflL pflS : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse  : parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s)
    (hSpLo   : 320 ≤ s.stackSp.toNat)
    (hSpHi   : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMktHi  : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hMktNW  : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hDexNW  : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hFLNW   : (AccountView.dataPtr pflL).toNat + PflOff.size.toNat < 2 ^ 64)
    (hFSNW   : (AccountView.dataPtr pflS).toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjLM : spansDisjoint (AccountView.dataPtr pflL) PflOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjSM : spansDisjoint (AccountView.dataPtr pflS) PflOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hOk     : Program.handleForceClosePair input s = .ok () s') :
    let mData := AccountView.dataPtr mkt
    let oiL0  := s.readU64 (mData + MktOff.oiLong)
    let oiS0  := s.readU64 (mData + MktOff.oiShort)
    ∃ q : UInt64,
      0 < q.toNat ∧ q.toNat ≤ oiL0.toNat ∧ q.toNat ≤ oiS0.toNat ∧
      s'.readU64 (mData + MktOff.oiLong)  = oiL0 - q ∧
      s'.readU64 (mData + MktOff.oiShort) = oiS0 - q ∧
      (s'.readU64 (mData + MktOff.oiLong)).toNat  < oiL0.toNat ∧
      (s'.readU64 (mData + MktOff.oiShort)).toNat < oiS0.toNat := by
  intro mData oiL0 oiS0
  have hMDataNW : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hMktNW
  have hMktSz : MktOff.size.toNat = 400 := rfl; have hPflSz : PflOff.size.toNat = 976 := rfl
  unfold Program.handleForceClosePair at hOk
  rcases (do_bind_ok_iff ..).mp hOk with ⟨_, _, hP, k⟩; rw [hParse] at hP; cases hP
  rcases (do_bind_pure_ok_iff (pureM_prog_requireWritable _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_requireWritable _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_requireWritable _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_requireWritable _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_requireKeyNe _ _ _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_checkOwnedMagic _ _ _ _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_checkOwnedMagic _ _ _ _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_checkOwnedMagic _ _ _ _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_checkOwnedMagic _ _ _ _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_requireKeyEq _ _ _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_requireKeyEq _ _ _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_requireKeyEq _ _ _) ..).mp k with ⟨_, _, k⟩
  have k := peel_ld8 k; have k := ((do_require_bind_ok ..).mp k).2
  -- `getClockSlot` (cost 40):
  rcases (do_bind_ok_iff ..).mp k with ⟨curSlot, sClk, hClk, k⟩
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSpNe40 : s.stackSp - 40 ≠ 0 := fun hz => by
    have hSub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega); rw [hz] at hSub; simp at hSub; omega
  have ⟨_, hClkSp, _⟩ := prog_getClockSlot_ok_spec curSlot s sClk (by omega) hSpNe40 hClk
  have hPClk : PreservesOi mData 40 s sClk := PreservesOi.of_stack_only hMktHi hMDataNW
    (by rw [hClkSp, u64_sub_toNat_noWrap (by omega)]; omega)
    (by rw [hClkSp, u64_sub_toNat_noWrap (by omega)]; omega)
    (prog_getClockSlot_stack_frame curSlot s sClk (by omega) hSpHi hSpNe40 hClk)
  -- Read-only guards + `findLegLoop` × 2:
  have k := peel_ld64 k; have k := peel_ld64 k
  rcases (do_bind_pure_ok_iff (PureM.checkedAdd64 _ _) ..).mp k with ⟨_, _, k⟩
  have k := ((do_require_bind_ok ..).mp k).2; have k := peel_ld64 k
  rcases (do_bind_ok_iff ..).mp k with ⟨slotL, s21, hFL, k⟩
  rcases (do_bind_ok_iff ..).mp k with ⟨slotS, s22, hFS, k⟩
  rcases (do_require_bind_ok ..).mp k with ⟨hSlotB, k⟩
  have hSlotL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hSlotB).1)
  have hSlotS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hSlotB).2)
  have hs21 : s21 = sClk := (T2.findLegLoop_found_active _ _ _ hFL hSlotL).1; subst s21
  have hs22 : s22 = sClk := (T2.findLegLoop_found_active _ _ _ hFS hSlotS).1; subst s22
  rcases (do_bind_pure_ok_iff (pureM_prog_requireKeyEq _ _ _) ..).mp k with ⟨_, _, k⟩
  rcases (do_bind_pure_ok_iff (pureM_prog_requireKeyEq _ _ _) ..).mp k with ⟨_, _, k⟩
  have k := peel_ld8 k; have k := peel_ld8 k; have k := ((do_require_bind_ok ..).mp k).2
  -- `settleAndRefreshLeg` × 2 (cost 56 + 56 = 112):
  rcases (do_bind_ok_iff ..).mp k with ⟨_, sL1, hSetL, k⟩
  have hPSetL := settleAndRefreshLeg_oiSafe hMktHi hMDataNW hDexNW hFLNW hDisjDM hDisjLM hSlotL
    sClk _ sL1 (by have := hPClk.2.1; omega) (Nat.le_trans hPClk.1 hSpHi) hSetL
  rcases (do_bind_ok_iff ..).mp k with ⟨_, sS1, hSetS, k⟩
  have hPSetS := settleAndRefreshLeg_oiSafe hMktHi hMDataNW hDexNW hFSNW hDisjDM hDisjSM hSlotS
    sL1 _ sS1 (by have := hPClk.2.1; have := hPSetL.2.1; omega) (Nat.le_trans hPSetL.1 (Nat.le_trans hPClk.1 hSpHi)) hSetS
  -- S10: load `rLegL`, `rLegS`, `oiL`, `oiS`, `rMktL`, `rMktS`, check `> 0`, compute `capL`, `capS` (cost 8 + 8 = 16):
  have k := peel_ld64 k; have k := peel_ld64 k
  have k := peel_ld64 k; have k := peel_ld64 k
  have k := peel_ld64 k; have k := peel_ld64 k
  have k := ((do_require_bind_ok ..).mp k).2
  have hPPre : PreservesOi mData 152 s sS1 := (hPClk.trans hPSetL).trans hPSetS
  have hOiLEq : sS1.readU64 (mData + MktOff.oiLong) = oiL0 := hPPre.readU64_oiLong hMDataNW
  have hOiSEq : sS1.readU64 (mData + MktOff.oiShort) = oiS0 := hPPre.readU64_oiShort hMDataNW
  have hCapSafe : ∀ oi rMkt rLeg : UInt64,
      WritesOiSafe mData 8 (if oi == rMkt then pure (if rLeg < oi then rLeg else oi)
        else do let c ← Math.mulDiv64 rLeg oi rMkt; pure (if c < oi then c else oi)) := fun _ _ _ =>
    WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure _).weaken (by omega)) fun _ =>
      WritesOiSafe.bind (c1 := 8) (c2 := 0) (WritesOiSafe.mulDiv64 hMktHi hMDataNW _ _ _) fun _ => WritesOiSafe.pure _
  have peel_cap : ∀ {oi rMkt rLeg : UInt64} {cont : UInt64 → SolanaM Unit} {st : SvmState},
      8 ≤ st.stackSp.toNat → st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (if oi == rMkt then do let cap ← pure (if rLeg < oi then rLeg else oi); cont cap
       else do let c ← Math.mulDiv64 rLeg oi rMkt; let cap ← pure (if c < oi then c else oi); cont cap) st = .ok () s' →
      ∃ cap st', cont cap st' = .ok () s' ∧ cap.toNat ≤ oi.toNat ∧ PreservesOi mData 8 st st' := by
    intro oi rMkt rLeg cont st hSLo hSHi hOkC
    by_cases hEq : (oi == rMkt) = true
    · simp only [hEq, ↓reduceIte] at hOkC
      rcases (do_bind_ok_iff ..).mp hOkC with ⟨_, _, hP, hC⟩; cases hP
      refine ⟨_, _, hC, ?_, (PreservesOi.refl mData st).weaken (by omega)⟩
      split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    · have hEqF : (oi == rMkt) = false := Bool.eq_false_iff.mpr hEq
      simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at hOkC
      rcases (do_bind_ok_iff ..).mp hOkC with ⟨c, st', hMd, hRest⟩
      rcases (do_bind_ok_iff ..).mp hRest with ⟨_, _, hP, hC⟩; cases hP
      refine ⟨_, _, hC, ?_, WritesOiSafe.mulDiv64 hMktHi hMDataNW _ _ _ st c st' hSLo hSHi hMd⟩
      split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
  rcases peel_cap
    (by have := hPClk.2.1; have := hPSetL.2.1; have := hPSetS.2.1; omega)
    (Nat.le_trans hPSetS.1 (Nat.le_trans hPSetL.1 (Nat.le_trans hPClk.1 hSpHi))) k with
    ⟨capL, sC1, k, hCapLLe', hPC1⟩
  have hCapLLe : capL.toNat ≤ oiL0.toNat := by rw [← hOiLEq]; exact hCapLLe'
  rcases peel_cap
    (by have := hPPre.2.1; have := hPC1.2.1; omega)
    (Nat.le_trans hPC1.1 (Nat.le_trans hPPre.1 hSpHi)) k with
    ⟨capS, sC2, k, hCapSLe', hPC2⟩
  have hCapSLe : capS.toNat ≤ oiS0.toNat := by rw [← hOiSEq]; exact hCapSLe'
  let q := if capL < capS then capL else capS
  rcases (do_require_bind_ok ..).mp k with ⟨hQGt, k⟩
  have hQPosN : 0 < q.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQGt)
  have hQLeL : q.toNat ≤ oiL0.toNat := by
    dsimp only [q]; by_cases hLt : capL < capS
    · simp only [hLt, ↓reduceIte]; exact hCapLLe
    · simp only [hLt, ↓reduceIte]
      have : capS.toNat ≤ capL.toNat := Nat.le_of_not_lt fun h => hLt (UInt64.lt_iff_toNat_lt.mpr h)
      exact Nat.le_trans this hCapLLe
  have hQLeS : q.toNat ≤ oiS0.toNat := by
    dsimp only [q]; by_cases hLt : capL < capS
    · simp only [hLt, ↓reduceIte]
      have : capL.toNat < capS.toNat := UInt64.lt_iff_toNat_lt.mp hLt
      exact Nat.le_trans (Nat.le_of_lt this) hCapSLe
    · simp only [hLt, ↓reduceIte]; exact hCapSLe
  -- `sideCapAndRedU64` × 2 (cost 16 + 16 = 32):
  have hSideCapSafe : ∀ a b c d, WritesOiSafe mData 16 (Program.sideCapAndRedU64 a b c d) := fun a b c d => by
    unfold Program.sideCapAndRedU64
    refine WritesOiSafe.bind0 (WritesOiSafe.require _ _) fun _ => ?_
    have hCont : ∀ cap, WritesOiSafe mData 8 (do
        SolanaM.require (decide (d ≤ cap)) PErr.invalidParams
        let red0 ← Program.proportionalRawRedU64 d c b a
        let red := if d == cap then c else red0
        SolanaM.require (decide (red > 0) && decide (c ≥ red) && decide (b ≥ red)) PErr.invalidParams
        pure red) := fun _ =>
      WritesOiSafe.bind0 (WritesOiSafe.require _ _) fun _ =>
      WritesOiSafe.bind (c1 := 8) (c2 := 0) (by
        unfold Program.proportionalRawRedU64
        exact WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure _).weaken (by omega)) fun _ =>
          WritesOiSafe.ite _ (fun _ => (WritesOiSafe.pure _).weaken (by omega)) fun _ =>
          WritesOiSafe.bind (c1 := 8) (c2 := 0) (WritesOiSafe.mulDiv64Ceil hMktHi hMDataNW _ _ _) fun _ => WritesOiSafe.pure _)
        fun _ => WritesOiSafe.bind0 (WritesOiSafe.require _ _) fun _ => WritesOiSafe.pure _
    refine WritesOiSafe.ite _
      (fun _ => (WritesOiSafe.bind0 (WritesOiSafe.pure _) hCont).weaken (by omega))
      (fun _ => WritesOiSafe.bind (c1 := 8) (c2 := 8) (WritesOiSafe.mulDiv64 hMktHi hMDataNW _ _ _) fun _ =>
        WritesOiSafe.bind0 (WritesOiSafe.pure _) hCont)
  rcases (do_bind_ok_iff ..).mp k with ⟨redL, sPr1, hPr1, k⟩
  have hPPr1 := hSideCapSafe _ _ _ _ sC2 redL sPr1
    (by have := hPPre.2.1; have := hPC1.2.1; have := hPC2.2.1; omega)
    (Nat.le_trans hPC2.1 (Nat.le_trans hPC1.1 (Nat.le_trans hPPre.1 hSpHi))) hPr1
  rcases (do_bind_ok_iff ..).mp k with ⟨redS, sPr2, hPr2, k⟩
  have hPPr2 := hSideCapSafe _ _ _ _ sPr1 redS sPr2
    (by have := hPPre.2.1; have := hPC1.2.1; have := hPC2.2.1; have := hPPr1.2.1; omega)
    (Nat.le_trans hPPr1.1 (Nat.le_trans hPC2.1 (Nat.le_trans hPC1.1 (Nat.le_trans hPPre.1 hSpHi)))) hPr2
  have hPPreAll := (((hPPre.trans hPC1).trans hPC2).trans hPPr1).trans hPPr2
  -- `bilateralReduceCore` drops both OI fields by `q`, then `freeLegIfEmpty` × 2 + `log64` are OI-safe:
  rcases (do_bind_ok_iff ..).mp k with ⟨_, sBrc, hBrc, kPost⟩
  have ⟨hBrcL, hBrcS, hBrcSp⟩ := bilateralReduceCore_oi_progress
    (by have := hPPreAll.2.1; omega) (Nat.le_trans hPPreAll.1 hSpHi)
    hMktHi hMDataNW hFLNW hFSNW hDisjLM hDisjSM hSlotL hSlotS hBrc
  have hPostSafe : WritesOiSafe mData 0 (do
      Program.freeLegIfEmpty (AccountView.dataPtr pflL) slotL
      Program.freeLegIfEmpty (AccountView.dataPtr pflS) slotS
      LeanSVM.log64 EvtTag.forceClose (sClk.readU64 (mData + MktOff.marketId)) q
        (sS1.readU64 (mData + MktOff.oiLong) - q) curSlot) :=
    WritesOiSafe.bind0 (freeLegIfEmpty_oiSafe hMDataNW hFLNW hDisjLM hSlotL) fun _ =>
    WritesOiSafe.bind0 (freeLegIfEmpty_oiSafe hMDataNW hFSNW hDisjSM hSlotS) fun _ =>
    WritesOiSafe.log64 _ _ _ _ _
  have hPost : PreservesOi mData 0 sBrc s' :=
    hPostSafe sBrc () s' (Nat.zero_le _) (Nat.le_trans hBrcSp (Nat.le_trans hPPreAll.1 hSpHi)) kPost
  have hFinL : s'.readU64 (mData + MktOff.oiLong) = oiL0 - q := by
    rw [hPost.readU64_oiLong hMDataNW, hBrcL, hPPreAll.readU64_oiLong hMDataNW]
  have hFinS : s'.readU64 (mData + MktOff.oiShort) = oiS0 - q := by
    rw [hPost.readU64_oiShort hMDataNW, hBrcS, hPPreAll.readU64_oiShort hMDataNW]
  exact ⟨q, hQPosN, hQLeL, hQLeS, hFinL, hFinS,
    by rw [hFinL, u64_sub_toNat_noWrap hQLeL]; omega,
    by rw [hFinS, u64_sub_toNat_noWrap hQLeS]; omega⟩

/-- **Bounded `Op 15` Step Count (`op15_bounded_steps_of_strict_oi_drop`)**:
    Any sequence of `k` succeeding `Op 15` steps strictly decreasing `oi` satisfies `k ≤ oi 0`. -/
theorem op15_bounded_steps_of_strict_oi_drop
    (oi : Nat → Nat) (k : Nat) (hDrop : ∀ i, i < k → oi (i + 1) < oi i) : k ≤ oi 0 := by
  have hLe : ∀ j, j ≤ k → oi j + j ≤ oi 0 := by
    intro j hj; induction j with
    | zero => simp
    | succ m ih => have := hDrop m (by omega); have := ih (by omega); omega
  have := hLe k (Nat.le_refl k); omega

/-! ### Stage 3: Constructive `Op 16 (ResolveMarket)` + Simplified `sweepResolvedDust` -/

private def inResFields (mData x : UInt64) : Prop :=
  x = mData + MktOff.status ∨ inSpan (mData + MktOff.resolvedNum) 8 x ∨ inSpan (mData + MktOff.resolvedDen) 8 x

private theorem sweepResolvedDust_succeeds {dData mData : Ptr} {s : SvmState}
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hResGe  : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (hInsGe  : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat)
    (hInsOv  : (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat < 2 ^ 64)
    (hTInsOv : (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat < 2 ^ 64)
    (hRewOv  : (s.readU64 (mData + MktOff.rewardAccrued)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
               (s.readU64 (mData + MktOff.insurance)).toNat < 2 ^ 64)
    (hTRewOv : (s.readU64 (dData + DexOff.totalRewards)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
               (s.readU64 (mData + MktOff.insurance)).toNat < 2 ^ 64) :
    ∃ s', Program.sweepResolvedDust dData mData s = .ok () s' ∧
      ∀ x, inResFields mData x → s'.mem x = s.mem x := by
  have : DexOff.size.toNat = 128 := rfl; have : MktOff.size.toNat = 400 := rfl; have : (8 : UInt64).toNat = 8 := rfl
  have hMktDisj64 : ∀ (o1 o2 : UInt64) (st : SvmState) (v : UInt64),
      o1.toNat + 8 ≤ 400 → o2.toNat + 8 ≤ 400 → (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (mData + o1) v).readU64 (mData + o2) = st.readU64 (mData + o2) := fun o1 o2 st v h1 h2 hd => by
    have := u64_add_toNat_noWrap (a := mData) (b := o1) (by omega); have := u64_add_toNat_noWrap (a := mData) (b := o2) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span st _ x v (by omega)
      fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hd with h | h <;> omega
  have hDexDisjMkt64 : ∀ (od om : UInt64) (st : SvmState) (v : UInt64), od.toNat + 8 ≤ 128 → om.toNat + 8 ≤ 400 →
      (st.writeU64 (dData + od) v).readU64 (mData + om) = st.readU64 (mData + om) := fun od om st v h1 h2 => by
    have := u64_add_toNat_noWrap (a := dData) (b := od) (by omega); have := u64_add_toNat_noWrap (a := mData) (b := om) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span st _ x v (by omega)
      fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjDM with h | h <;> omega
  have hMktDisjDex64 : ∀ (om od : UInt64) (st : SvmState) (v : UInt64), om.toNat + 8 ≤ 400 → od.toNat + 8 ≤ 128 →
      (st.writeU64 (mData + om) v).readU64 (dData + od) = st.readU64 (dData + od) := fun om od st v h1 h2 => by
    have := u64_add_toNat_noWrap (a := mData) (b := om) (by omega); have := u64_add_toNat_noWrap (a := dData) (b := od) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span st _ x v (by omega)
      fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjDM with h | h <;> omega
  have hDexDisjDex64 : ∀ (o1 o2 : UInt64) (st : SvmState) (v : UInt64),
      o1.toNat + 8 ≤ 128 → o2.toNat + 8 ≤ 128 → (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (dData + o1) v).readU64 (dData + o2) = st.readU64 (dData + o2) := fun o1 o2 st v h1 h2 hd => by
    have := u64_add_toNat_noWrap (a := dData) (b := o1) (by omega); have := u64_add_toNat_noWrap (a := dData) (b := o2) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span st _ x v (by omega)
      fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hd with h | h <;> omega
  have hNotResMkt : ∀ (o : UInt64) (st : SvmState) (v : UInt64),
      o.toNat + 8 ≤ 400 → (o.toNat ≥ 5 ∧ (o.toNat + 8 ≤ 272 ∨ 288 ≤ o.toNat)) →
      ∀ x, inResFields mData x → (st.writeU64 (mData + o) v).mem x = st.mem x := fun o st v ho hsep x hx => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    apply mem_writeU64_outside_span st _ x v (by omega); intro hin; have := hin.1; have := hin.2
    rcases hx with rfl | h1 | h2
    · have : MktOff.status.toNat = 4 := rfl; have := u64_add_toNat_noWrap (a := mData) (b := MktOff.status) (by omega); omega
    · have : MktOff.resolvedNum.toNat = 272 := rfl; have := u64_add_toNat_noWrap (a := mData) (b := MktOff.resolvedNum) (by omega)
      have := h1.1; have := h1.2; rcases hsep.2 with h | h <;> omega
    · have : MktOff.resolvedDen.toNat = 280 := rfl; have := u64_add_toNat_noWrap (a := mData) (b := MktOff.resolvedDen) (by omega)
      have := h2.1; have := h2.2; rcases hsep.2 with h | h <;> omega
  have hNotResDex : ∀ (o : UInt64) (st : SvmState) (v : UInt64), o.toNat + 8 ≤ 128 →
      ∀ x, inResFields mData x → (st.writeU64 (dData + o) v).mem x = st.mem x := fun o st v ho x hx => by
    have := u64_add_toNat_noWrap (a := dData) (b := o) (by omega)
    apply mem_writeU64_outside_span st _ x v (by omega); intro hin; have := hin.1; have := hin.2
    rcases hx with rfl | h1 | h2
    · have : MktOff.status.toNat = 4 := rfl; have := u64_add_toNat_noWrap (a := mData) (b := MktOff.status) (by omega); rcases hDisjDM with h | h <;> omega
    · have : MktOff.resolvedNum.toNat = 272 := rfl; have := u64_add_toNat_noWrap (a := mData) (b := MktOff.resolvedNum) (by omega)
      have := h1.1; have := h1.2; rcases hDisjDM with h | h <;> omega
    · have : MktOff.resolvedDen.toNat = 280 := rfl; have := u64_add_toNat_noWrap (a := mData) (b := MktOff.resolvedDen) (by omega)
      have := h2.1; have := h2.2; rcases hDisjDM with h | h <;> omega
  have hOrphan : ∀ (st : SvmState) (hasInsAuth : Bool),
      (st.readU64 (mData + MktOff.insurance)).toNat ≤ (st.readU64 (dData + DexOff.totalInsurance)).toNat →
      (st.readU64 (mData + MktOff.rewardAccrued)).toNat + (st.readU64 (mData + MktOff.insurance)).toNat < 2 ^ 64 →
      (st.readU64 (dData + DexOff.totalRewards)).toNat + (st.readU64 (mData + MktOff.insurance)).toNat < 2 ^ 64 →
      ∃ st', (do
        if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
          storeU64 mData MktOff.insFronted 0
          if !hasInsAuth && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then
            let orphanIns ← loadU64 mData MktOff.insurance
            if orphanIns > 0 then
              storeU64 mData MktOff.insurance 0; Program.subU64At dData DexOff.totalInsurance orphanIns
              Program.addU64At mData MktOff.rewardAccrued orphanIns; Program.addU64At dData DexOff.totalRewards orphanIns) st = .ok () st' ∧
        ∀ x, inResFields mData x → st'.mem x = st.mem x := fun st hasInsAuth hIGe hROv hTROv => by
    by_cases hSt : (st.readU8 (mData + MktOff.status) == STATUS_RESOLVED) = true
    · let st0 := st.writeU64 (mData + MktOff.insFronted) 0
      have hSt0Res : ∀ x, inResFields mData x → st0.mem x = st.mem x :=
        hNotResMkt MktOff.insFronted st 0 (by decide) (by decide)
      have hSt0Ins : st0.readU64 (mData + MktOff.insurance) = st.readU64 (mData + MktOff.insurance) :=
        hMktDisj64 MktOff.insFronted MktOff.insurance st 0 (by decide) (by decide) (by decide)
      have hSt0TIns : st0.readU64 (dData + DexOff.totalInsurance) = st.readU64 (dData + DexOff.totalInsurance) :=
        hMktDisjDex64 MktOff.insFronted DexOff.totalInsurance st 0 (by decide) (by decide)
      have hSt0Rew : st0.readU64 (mData + MktOff.rewardAccrued) = st.readU64 (mData + MktOff.rewardAccrued) :=
        hMktDisj64 MktOff.insFronted MktOff.rewardAccrued st 0 (by decide) (by decide) (by decide)
      have hSt0TRew : st0.readU64 (dData + DexOff.totalRewards) = st.readU64 (dData + DexOff.totalRewards) :=
        hMktDisjDex64 MktOff.insFronted DexOff.totalRewards st 0 (by decide) (by decide)
      cases hasInsAuth with
      | true =>
        refine ⟨st0, step_ld8 ?_, hSt0Res⟩
        simp only [hSt, ↓reduceIte]
        refine step_st64 ?_
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
      | false =>
        by_cases hNz : (!decide (readPubkey st0 (mData + MktOff.rewardRecipient) = Pubkey.zero)) = true
        · let orph := st0.readU64 (mData + MktOff.insurance)
          by_cases hPos : orph > 0
          · let u1 := st0.writeU64 (mData + MktOff.insurance) 0
            let u2 := u1.writeU64 (dData + DexOff.totalInsurance) (u1.readU64 (dData + DexOff.totalInsurance) - orph)
            let u3 := u2.writeU64 (mData + MktOff.rewardAccrued) (u2.readU64 (mData + MktOff.rewardAccrued) + orph)
            let u4 := u3.writeU64 (dData + DexOff.totalRewards) (u3.readU64 (dData + DexOff.totalRewards) + orph)
            have hu1I : u1.readU64 (dData + DexOff.totalInsurance) = st.readU64 (dData + DexOff.totalInsurance) :=
              (hMktDisjDex64 MktOff.insurance DexOff.totalInsurance st0 0 (by decide) (by decide)).trans hSt0TIns
            have hu2R : u2.readU64 (mData + MktOff.rewardAccrued) = st.readU64 (mData + MktOff.rewardAccrued) :=
              (hDexDisjMkt64 DexOff.totalInsurance MktOff.rewardAccrued u1 _ (by decide) (by decide)).trans
                ((hMktDisj64 MktOff.insurance MktOff.rewardAccrued st0 0 (by decide) (by decide) (by decide)).trans hSt0Rew)
            have hu3TR : u3.readU64 (dData + DexOff.totalRewards) = st.readU64 (dData + DexOff.totalRewards) :=
              (hMktDisjDex64 MktOff.rewardAccrued DexOff.totalRewards u2 _ (by decide) (by decide)).trans
                ((hDexDisjDex64 DexOff.totalInsurance DexOff.totalRewards u1 _ (by decide) (by decide) (by decide)).trans
                  ((hMktDisjDex64 MktOff.insurance DexOff.totalRewards st0 0 (by decide) (by decide)).trans hSt0TRew))
            refine ⟨u4, step_ld8 ?_, fun x hx =>
              (hNotResDex DexOff.totalRewards u3 _ (by decide) x hx).trans
              ((hNotResMkt MktOff.rewardAccrued u2 _ (by decide) (by decide) x hx).trans
              ((hNotResDex DexOff.totalInsurance u1 _ (by decide) x hx).trans
              ((hNotResMkt MktOff.insurance st0 0 (by decide) (by decide) x hx).trans (hSt0Res x hx))))⟩
            simp only [hSt, ↓reduceIte]
            refine step_st64 ?_
            simp only [Bool.not_false, Bool.true_and]
            refine step_ok ((prog_pubkeyIsZero_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
            dsimp only [st0] at hNz; simp only [hNz, ↓reduceIte]; refine step_ld64 ?_; dsimp only [orph, st0] at hPos; simp only [hPos, ↓reduceIte]
            exact step_st64 (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by change orph.toNat ≤ (u1.readU64 (dData + DexOff.totalInsurance)).toNat; dsimp only [orph]; rw [hu1I, hSt0Ins]; exact hIGe, rfl⟩)
              (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by change (u2.readU64 (mData + MktOff.rewardAccrued)).toNat + orph.toNat < 2 ^ 64; dsimp only [orph]; rw [hu2R, hSt0Ins]; exact hROv, rfl⟩)
                ((prog_addU64At_ok_iff ..).mpr ⟨by change (u3.readU64 (dData + DexOff.totalRewards)).toNat + orph.toNat < 2 ^ 64; dsimp only [orph]; rw [hu3TR, hSt0Ins]; exact hTROv, rfl⟩)))
          · refine ⟨st0, step_ld8 ?_, hSt0Res⟩
            simp only [hSt, ↓reduceIte]
            refine step_st64 ?_
            simp only [Bool.not_false, Bool.true_and]
            refine step_ok ((prog_pubkeyIsZero_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
            dsimp only [st0] at hNz; simp only [hNz, ↓reduceIte]; refine step_ld64 ?_; dsimp only [orph, st0] at hPos; simp only [hPos, ↓reduceIte]; rfl
        · refine ⟨st0, step_ld8 ?_, hSt0Res⟩
          simp only [hSt, ↓reduceIte]
          refine step_st64 ?_
          simp only [Bool.not_false, Bool.true_and]
          refine step_ok ((prog_pubkeyIsZero_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
          have hNzF : (!decide (readPubkey st0 (mData + MktOff.rewardRecipient) = Pubkey.zero)) = false := by
            cases h : (!decide (readPubkey st0 (mData + MktOff.rewardRecipient) = Pubkey.zero)) <;> simp_all
          dsimp only [st0] at hNzF; simp only [hNzF, Bool.false_eq_true, ↓reduceIte]; rfl
    · refine ⟨st, step_ld8 ?_, fun _ _ => rfl⟩
      have hStF : (st.readU8 (mData + MktOff.status) == STATUS_RESOLVED) = false := by
        cases h : (st.readU8 (mData + MktOff.status) == STATUS_RESOLVED) <;> simp_all
      simp only [hStF, Bool.false_eq_true, ↓reduceIte]; rfl
  unfold Program.sweepResolvedDust
  by_cases hPnl0 : (s.readU64 (mData + MktOff.totalPosPnl) == 0) = true
  · let hasInsAuth : Bool := !decide (readPubkey s (mData + MktOff.insuranceAuth) = Pubkey.zero)
    let dust := s.readU64 (mData + MktOff.realizedPool)
    by_cases hDust : dust > 0
    · let s1 := s.writeU64 (mData + MktOff.realizedPool) 0
      let s2 := s1.writeU64 (dData + DexOff.totalResidual) (s1.readU64 (dData + DexOff.totalResidual) - dust)
      have hs1Res : s1.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) :=
        hMktDisjDex64 MktOff.realizedPool DexOff.totalResidual s 0 (by decide) (by decide)
      have hs2Ins : s2.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) :=
        (hDexDisjMkt64 DexOff.totalResidual MktOff.insurance s1 _ (by decide) (by decide)).trans
          (hMktDisj64 MktOff.realizedPool MktOff.insurance s 0 (by decide) (by decide) (by decide))
      have hs2TIns : s2.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) :=
        (hDexDisjDex64 DexOff.totalResidual DexOff.totalInsurance s1 _ (by decide) (by decide) (by decide)).trans
          (hMktDisjDex64 MktOff.realizedPool DexOff.totalInsurance s 0 (by decide) (by decide))
      have hs2Rew : s2.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued) :=
        (hDexDisjMkt64 DexOff.totalResidual MktOff.rewardAccrued s1 _ (by decide) (by decide)).trans
          (hMktDisj64 MktOff.realizedPool MktOff.rewardAccrued s 0 (by decide) (by decide) (by decide))
      have hs2TRew : s2.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) :=
        (hDexDisjDex64 DexOff.totalResidual DexOff.totalRewards s1 _ (by decide) (by decide) (by decide)).trans
          (hMktDisjDex64 MktOff.realizedPool DexOff.totalRewards s 0 (by decide) (by decide))
      have hS2Res : ∀ x, inResFields mData x → s2.mem x = s.mem x := fun x hx =>
        (hNotResDex DexOff.totalResidual s1 _ (by decide) x hx).trans (hNotResMkt MktOff.realizedPool s 0 (by decide) (by decide) x hx)
      have hToIns : ∃ s5, (do
          Program.addU64At mData MktOff.insurance dust; Program.addU64At dData DexOff.totalInsurance dust
          if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
            storeU64 mData MktOff.insFronted 0
            if !hasInsAuth && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then
              let orphanIns ← loadU64 mData MktOff.insurance
              if orphanIns > 0 then
                storeU64 mData MktOff.insurance 0; Program.subU64At dData DexOff.totalInsurance orphanIns
                Program.addU64At mData MktOff.rewardAccrued orphanIns; Program.addU64At dData DexOff.totalRewards orphanIns) s2 = .ok () s5 ∧
          ∀ x, inResFields mData x → s5.mem x = s.mem x := by
        let s3 := s2.writeU64 (mData + MktOff.insurance) (s2.readU64 (mData + MktOff.insurance) + dust)
        let s4 := s3.writeU64 (dData + DexOff.totalInsurance) (s3.readU64 (dData + DexOff.totalInsurance) + dust)
        have hs3TIns : s3.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) :=
          (hMktDisjDex64 MktOff.insurance DexOff.totalInsurance s2 _ (by decide) (by decide)).trans hs2TIns
        have hs4Ins : s4.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) + dust :=
          (hDexDisjMkt64 DexOff.totalInsurance MktOff.insurance s3 _ (by decide) (by decide)).trans
            ((SvmState.readU64_writeU64_same s2 _ _).trans (by rw [hs2Ins]))
        have hs4TIns : s4.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) + dust :=
          (SvmState.readU64_writeU64_same s3 _ _).trans (by rw [hs3TIns])
        have hs4Rew : s4.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued) :=
          (hDexDisjMkt64 DexOff.totalInsurance MktOff.rewardAccrued s3 _ (by decide) (by decide)).trans
            ((hMktDisj64 MktOff.insurance MktOff.rewardAccrued s2 _ (by decide) (by decide) (by decide)).trans hs2Rew)
        have hs4TRew : s4.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) :=
          (hDexDisjDex64 DexOff.totalInsurance DexOff.totalRewards s3 _ (by decide) (by decide) (by decide)).trans
            ((hMktDisjDex64 MktOff.insurance DexOff.totalRewards s2 _ (by decide) (by decide)).trans hs2TRew)
        obtain ⟨s5, hOrph, hOrphF⟩ := hOrphan s4 hasInsAuth
          (by rw [hs4Ins, hs4TIns, u64_add_toNat_noWrap hInsOv, u64_add_toNat_noWrap hTInsOv]; omega)
          (by rw [hs4Rew, hs4Ins, u64_add_toNat_noWrap hInsOv]; omega)
          (by rw [hs4TRew, hs4Ins, u64_add_toNat_noWrap hInsOv]; omega)
        exact ⟨s5, step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hs2Ins]; exact hInsOv, rfl⟩)
          (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hs3TIns]; exact hTInsOv, rfl⟩) hOrph),
          fun x hx => (hOrphF x hx).trans ((hNotResDex DexOff.totalInsurance s3 _ (by decide) x hx).trans
            ((hNotResMkt MktOff.insurance s2 _ (by decide) (by decide) x hx).trans (hS2Res x hx)))⟩
      by_cases hAuthT : hasInsAuth = true
      · obtain ⟨s5, hTail, hRes⟩ := hToIns
        refine ⟨s5, step_ld64 ?_, hRes⟩
        simp only [hPnl0, ↓reduceIte]
        refine step_ok ((prog_pubkeyIsZero_ok_iff ..).mpr ⟨rfl, rfl⟩) (step_ld64 ?_)
        dsimp only [dust] at hDust; simp only [hDust, ↓reduceIte]
        refine step_st64 (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hs1Res]; exact hResGe, rfl⟩) ?_)
        dsimp only [hasInsAuth] at hAuthT hTail; simp only [hAuthT, ↓reduceIte] at hTail ⊢; exact hTail
      · have hAuthF : hasInsAuth = false := Bool.eq_false_iff.mpr hAuthT
        by_cases hNz : (!decide (readPubkey s2 (mData + MktOff.rewardRecipient) = Pubkey.zero)) = true
        · have hDustN : dust.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat := rfl
          let s3 := s2.writeU64 (mData + MktOff.rewardAccrued) (s2.readU64 (mData + MktOff.rewardAccrued) + dust)
          let s4 := s3.writeU64 (dData + DexOff.totalRewards) (s3.readU64 (dData + DexOff.totalRewards) + dust)
          have hs3TRew : s3.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) :=
            (hMktDisjDex64 MktOff.rewardAccrued DexOff.totalRewards s2 _ (by decide) (by decide)).trans hs2TRew
          have hs4Ins : s4.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) :=
            (hDexDisjMkt64 DexOff.totalRewards MktOff.insurance s3 _ (by decide) (by decide)).trans
              ((hMktDisj64 MktOff.rewardAccrued MktOff.insurance s2 _ (by decide) (by decide) (by decide)).trans hs2Ins)
          have hs4TIns : s4.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) :=
            (hDexDisjDex64 DexOff.totalRewards DexOff.totalInsurance s3 _ (by decide) (by decide) (by decide)).trans
              ((hMktDisjDex64 MktOff.rewardAccrued DexOff.totalInsurance s2 _ (by decide) (by decide)).trans hs2TIns)
          have hs4Rew : s4.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued) + dust :=
            (hDexDisjMkt64 DexOff.totalRewards MktOff.rewardAccrued s3 _ (by decide) (by decide)).trans
              ((SvmState.readU64_writeU64_same s2 _ _).trans (by rw [hs2Rew]))
          have hs4TRew : s4.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) + dust :=
            (SvmState.readU64_writeU64_same s3 _ _).trans (by rw [hs3TRew])
          obtain ⟨s5, hOrph, hOrphF⟩ := hOrphan s4 hasInsAuth
            (by rw [hs4Ins, hs4TIns]; exact hInsGe)
            (by rw [hs4Rew, hs4Ins, u64_add_toNat_noWrap (by omega), hDustN]; exact hRewOv)
            (by rw [hs4TRew, hs4Ins, u64_add_toNat_noWrap (by omega), hDustN]; exact hTRewOv)
          refine ⟨s5, step_ld64 ?_, fun x hx => (hOrphF x hx).trans ((hNotResDex DexOff.totalRewards s3 _ (by decide) x hx).trans
            ((hNotResMkt MktOff.rewardAccrued s2 _ (by decide) (by decide) x hx).trans (hS2Res x hx)))⟩
          simp only [hPnl0, ↓reduceIte]
          refine step_ok ((prog_pubkeyIsZero_ok_iff ..).mpr ⟨rfl, rfl⟩) (step_ld64 ?_)
          dsimp only [dust] at hDust; simp only [hDust, ↓reduceIte]
          refine step_st64 (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hs1Res]; exact hResGe, rfl⟩) ?_)
          dsimp only [hasInsAuth] at hAuthF hOrph; simp only [hAuthF, Bool.false_eq_true, ↓reduceIte] at hOrph ⊢
          refine step_ok ((prog_pubkeyIsZero_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_; dsimp only [s2, s1, dust] at hNz; simp only [hNz, ↓reduceIte]
          exact step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hs2Rew]; omega, rfl⟩)
            (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hs3TRew]; omega, rfl⟩) hOrph)
        · obtain ⟨s5, hTail, hRes⟩ := hToIns
          have hNzF : (!decide (readPubkey s2 (mData + MktOff.rewardRecipient) = Pubkey.zero)) = false := by
            cases h : (!decide (readPubkey s2 (mData + MktOff.rewardRecipient) = Pubkey.zero)) <;> simp_all
          refine ⟨s5, step_ld64 ?_, hRes⟩
          simp only [hPnl0, ↓reduceIte]
          refine step_ok ((prog_pubkeyIsZero_ok_iff ..).mpr ⟨rfl, rfl⟩) (step_ld64 ?_)
          dsimp only [dust] at hDust; simp only [hDust, ↓reduceIte]
          refine step_st64 (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hs1Res]; exact hResGe, rfl⟩) ?_)
          dsimp only [hasInsAuth] at hAuthF hTail; simp only [hAuthF, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
          refine step_ok ((prog_pubkeyIsZero_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
          dsimp only [s2, s1, dust] at hNzF; simp only [hNzF, Bool.false_eq_true, ↓reduceIte]; exact hTail
    · obtain ⟨s5, hOrph, hOrphF⟩ := hOrphan s hasInsAuth hInsGe (by omega) (by omega)
      refine ⟨s5, step_ld64 ?_, hOrphF⟩
      simp only [hPnl0, ↓reduceIte]
      refine step_ok ((prog_pubkeyIsZero_ok_iff ..).mpr ⟨rfl, rfl⟩) (step_ld64 ?_)
      dsimp only [dust] at hDust; simp only [hDust, ↓reduceIte]; exact hOrph
  · refine ⟨s, step_ld64 ?_, fun _ _ => rfl⟩
    have hF : (s.readU64 (mData + MktOff.totalPosPnl) == 0) = false := by
      cases h : (s.readU64 (mData + MktOff.totalPosPnl) == 0) <;> simp_all
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; rfl

/-- **Stage 3 (`op16_resolveMarket_succeeds` — Constructive on Compiled `Program.handleResolveMarket`)**:
    Once a wind-down market reaches `OI = 0` (`oiLong = oiShort = rawBasisLong = rawBasisShort = activeLegs = 0`),
    executing compiled `Program.handleResolveMarket input s` (including `sweepResolvedDust`)
    **UNCONDITIONALLY SUCCEEDS**, setting:
      - `mkt.status      := STATUS_RESOLVED`,
      - `mkt.resolvedNum := min(realizedPool, totalPosPnl)`,
      - `mkt.resolvedDen := totalPosPnl`! -/
theorem op16_resolveMarket_succeeds {input : Ptr} {s : SvmState}
    {dex mkt : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse   : parseStrict2 input PErr.aliasedAccounts s = .ok (dex, mkt, ix, progId) s)
    (hDexWr   : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0)
    (hMktWr   : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn  : accOwner s dex = readPubkey s progId)
    (hDexLen  : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMag  : s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX)
    (hMktOwn  : accOwner s mkt = readPubkey s progId)
    (hMktLen  : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMktMag  : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hMktDex  : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex))
    (hWD      : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN)
    (hOiL0    : s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0)
    (hOiS0    : s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0)
    (hRawL0   : s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong) = 0)
    (hRawS0   : s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort) = 0)
    (hAct0    : s.readU64 (AccountView.dataPtr mkt + MktOff.activeLegs) = 0)
    (hDNW     : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW     : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hDisjDM  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hResGe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat)
    (hInsGe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat)
    (hInsOv   : (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat < 2 ^ 64)
    (hTInsOv  : (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat < 2 ^ 64)
    (hRewOv   : (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat < 2 ^ 64)
    (hTRewOv  : (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat < 2 ^ 64) :
    let mData  := AccountView.dataPtr mkt
    let rPool  := s.readU64 (mData + MktOff.realizedPool)
    let totPnl := s.readU64 (mData + MktOff.totalPosPnl)
    ∃ s', Program.handleResolveMarket input s = .ok () s' ∧
          s'.readU8 (mData + MktOff.status) = STATUS_RESOLVED ∧
          s'.readU64 (mData + MktOff.resolvedNum) = (if rPool < totPnl then rPool else totPnl) ∧
          s'.readU64 (mData + MktOff.resolvedDen) = totPnl := by
  intro mData rPool totPnl
  let dData := AccountView.dataPtr dex
  have hDDataNW : dData.toNat + DexOff.size.toNat < 2 ^ 64 := hDNW
  have hMDataNW : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hMNW
  have hDisjDM' : spansDisjoint dData DexOff.size mData MktOff.size := hDisjDM
  let resNum := if rPool < totPnl then rPool else totPnl
  let s1 := s.writeU64 (mData + MktOff.resolvedNum) resNum
  let s2 := s1.writeU64 (mData + MktOff.resolvedDen) totPnl
  let s3 := s2.writeU8 (mData + MktOff.status) STATUS_RESOLVED
  have : DexOff.size.toNat = 128 := rfl; have : MktOff.size.toNat = 400 := rfl; have : (8 : UInt64).toNat = 8 := rfl
  have cSt : MktOff.status.toNat = 4 := rfl; have cRN : MktOff.resolvedNum.toNat = 272 := rfl; have cRD : MktOff.resolvedDen.toNat = 280 := rfl
  have aSt := u64_add_toNat_noWrap (a := mData) (b := MktOff.status) (by omega)
  have aRN := u64_add_toNat_noWrap (a := mData) (b := MktOff.resolvedNum) (by omega)
  have aRD := u64_add_toNat_noWrap (a := mData) (b := MktOff.resolvedDen) (by omega)
  have hS3Out : ∀ x : UInt64, ¬ inResFields mData x → s3.mem x = s.mem x := fun x hx => by
    have hNeSt : x ≠ mData + MktOff.status := fun h => hx (Or.inl h)
    have h3 : s3.mem x = s2.mem x := by dsimp only [s3, SvmState.writeU8]; simp [hNeSt]
    have h2 : s2.mem x = s1.mem x := mem_writeU64_outside_span s1 _ x totPnl (by omega) (fun h => hx (Or.inr (Or.inr h)))
    have h1 : s1.mem x = s.mem x := mem_writeU64_outside_span s _ x resNum (by omega) (fun h => hx (Or.inr (Or.inl h)))
    exact h3.trans (h2.trans h1)
  have hS3Mkt64 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 → (5 ≤ o.toNat ∧ (o.toNat + 8 ≤ 272 ∨ 288 ≤ o.toNat)) →
      s3.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep => by
    have ao := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hS3Out x fun hr => by
      have := hx.1; have := hx.2
      rcases hr with rfl | h1 | h2
      · omega
      · have := h1.1; have := h1.2; rcases hsep.2 with h | h <;> omega
      · have := h2.1; have := h2.2; rcases hsep.2 with h | h <;> omega
  have hS3Dex64 : ∀ (o : UInt64), o.toNat + 8 ≤ 128 → s3.readU64 (dData + o) = s.readU64 (dData + o) := fun o ho => by
    have ao := u64_add_toNat_noWrap (a := dData) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hS3Out x fun hr => by
      have := hx.1; have := hx.2
      rcases hr with rfl | h1 | h2
      · rcases hDisjDM' with h | h <;> omega
      · have := h1.1; have := h1.2; rcases hDisjDM' with h | h <;> omega
      · have := h2.1; have := h2.2; rcases hDisjDM' with h | h <;> omega
  obtain ⟨s4, hSweepOk, hSweepRes⟩ := sweepResolvedDust_succeeds hDDataNW hMDataNW hDisjDM'
    (by rw [hS3Mkt64 MktOff.realizedPool (by decide) (by decide), hS3Dex64 DexOff.totalResidual (by decide)]; exact hResGe)
    (by rw [hS3Mkt64 MktOff.insurance (by decide) (by decide), hS3Dex64 DexOff.totalInsurance (by decide)]; exact hInsGe)
    (by rw [hS3Mkt64 MktOff.insurance (by decide) (by decide), hS3Mkt64 MktOff.realizedPool (by decide) (by decide)]; exact hInsOv)
    (by rw [hS3Dex64 DexOff.totalInsurance (by decide), hS3Mkt64 MktOff.realizedPool (by decide) (by decide)]; exact hTInsOv)
    (by rw [hS3Mkt64 MktOff.rewardAccrued (by decide) (by decide), hS3Mkt64 MktOff.realizedPool (by decide) (by decide),
            hS3Mkt64 MktOff.insurance (by decide) (by decide)]; exact hRewOv)
    (by rw [hS3Dex64 DexOff.totalRewards (by decide), hS3Mkt64 MktOff.realizedPool (by decide) (by decide),
            hS3Mkt64 MktOff.insurance (by decide) (by decide)]; exact hTRewOv)
  let sFin : SvmState := { s4 with logs := s4.logs ++ [s!"{EvtTag.resolve} {s4.readU64 (mData + MktOff.marketId)} {resNum} {totPnl} {(0 : UInt64)}"] }
  refine ⟨sFin, ?_, ?_, ?_, ?_⟩
  · unfold Program.handleResolveMarket
    exact step_ok hParse (step_ok ((prog_requireWritable_ok_iff dex s s).mpr ⟨hDexWr, rfl⟩)
      (step_ok ((prog_requireWritable_ok_iff mkt s s).mpr ⟨hMktWr, rfl⟩)
      (step_ok ((prog_checkOwnedMagic_ok_iff dex progId DexOff.size MAGIC_DEX s s).mpr ⟨hDexOwn, hDexLen, hDexMag, rfl⟩)
      (step_ok ((prog_checkOwnedMagic_ok_iff mkt progId MktOff.size MAGIC_MARKET s s).mpr ⟨hMktOwn, hMktLen, hMktMag, rfl⟩)
      (step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hMktDex, rfl⟩)
      (step_ld8 (step_req (beq_iff_eq.mpr hWD)
        (step_ld64 (step_ld64 (step_ld64 (step_ld64 (step_ld64
          (step_req (by rw [hOiL0, hOiS0, hRawL0, hRawS0, hAct0]; rfl)
          (step_ld64 (step_ld64 (step_st64 (step_st64 (step_st8 (step_ok hSweepOk (step_ld64 rfl))))))))))))))))))))
  · change s4.mem (mData + MktOff.status) = STATUS_RESOLVED
    rw [hSweepRes _ (Or.inl rfl)]; simp [s3, SvmState.writeU8]
  · change s4.readU64 (mData + MktOff.resolvedNum) = resNum
    have h41 : s4.readU64 (mData + MktOff.resolvedNum) = s1.readU64 (mData + MktOff.resolvedNum) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        rw [hSweepRes x (Or.inr (Or.inl hx))]
        have : x ≠ mData + MktOff.status := fun h => by subst h; have := hx.1; omega
        have h32 : s3.mem x = s2.mem x := by dsimp only [s3, SvmState.writeU8]; simp [this]
        rw [h32]; exact mem_writeU64_outside_span s1 _ x totPnl (by omega) fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega
    rw [h41, SvmState.readU64_writeU64_same]
  · change s4.readU64 (mData + MktOff.resolvedDen) = totPnl
    have h42 : s4.readU64 (mData + MktOff.resolvedDen) = s2.readU64 (mData + MktOff.resolvedDen) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        rw [hSweepRes x (Or.inr (Or.inr hx))]
        have : x ≠ mData + MktOff.status := fun h => by subst h; have := hx.1; omega
        dsimp only [s3, SvmState.writeU8]; simp [this]
    rw [h42, SvmState.readU64_writeU64_same]

/-! ### Stage 4: Constructive `Op 17 (ClaimResolved)` + Leg/Zero Helpers -/

private theorem findLegLoop_succeeds_from (fData mid : UInt64) (s : SvmState)
    (slotIdx : UInt64) (hSlot : slotIdx.toNat < 8)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hMid : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = mid)
    (hFirst : ∀ j : Nat, j < slotIdx.toNat →
      s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) = 0 ∨
      s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.marketId) ≠ mid) :
    ∀ rem : Nat, rem ≤ 8 → 8 - rem ≤ slotIdx.toNat →
      Program.findLegLoop fData mid (UInt64.ofNat (8 - rem)) s = .ok slotIdx s := by
  intro rem; induction rem with
  | zero => intro _ hLe; omega
  | succ r ih =>
    intro hRem hLe
    have hIdxN : (UInt64.ofNat (8 - (r + 1))).toNat = 7 - r := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    have hNotGe : ¬ (UInt64.ofNat (8 - (r + 1)) ≥ MAX_LEGS) := fun hge => by
      have := UInt64.le_iff_toNat_le.mp hge; have : MAX_LEGS.toNat = 8 := rfl; omega
    have hNextIdx : UInt64.ofNat (8 - (r + 1)) + 1 = UInt64.ofNat (8 - r) := UInt64.toNat_inj.mp (by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [u64_add_toNat_noWrap (by omega), hIdxN, h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
    unfold Program.findLegLoop; simp only [hNotGe, ↓reduceDIte]
    by_cases hEq : 7 - r = slotIdx.toNat
    · have hIdxEq : UInt64.ofNat (8 - (r + 1)) = slotIdx := UInt64.toNat_inj.mp (by omega)
      rw [hIdxEq]
      refine step_ld8 ?_
      simp only [bne_iff_ne.mpr hAct, ↓reduceIte]
      refine step_ld64 ?_
      simp only [beq_iff_eq.mpr hMid, ↓reduceIte]; rfl
    · have hLt : 7 - r < slotIdx.toNat := by omega
      have hIdxOf : UInt64.ofNat (8 - (r + 1)) = UInt64.ofNat (7 - r) := by congr 1; omega
      rcases hFirst (7 - r) hLt with hA0 | hMNe
      · refine step_ld8 ?_
        rw [hIdxOf, hA0]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ← hIdxOf, hNextIdx]
        exact ih (by omega) (by omega)
      · refine step_ld8 ?_
        by_cases hActCur : s.readU8 (Program.legPtrAt fData (UInt64.ofNat (8 - (r + 1))) + LegOff.active) != 0
        · simp only [hActCur, ↓reduceIte]
          refine step_ld64 ?_
          rw [hIdxOf, beq_eq_false_iff_ne.mpr hMNe]
          simp only [Bool.false_eq_true, ↓reduceIte, ← hIdxOf, hNextIdx]
          exact ih (by omega) (by omega)
        · simp only [hActCur, Bool.false_eq_true, ↓reduceIte, hNextIdx]
          exact ih (by omega) (by omega)

private theorem findLegLoop_succeeds (fData mid : UInt64) (s : SvmState)
    (slotIdx : UInt64) (hSlot : slotIdx.toNat < 8)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hMid : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.marketId) = mid)
    (hFirst : ∀ j : Nat, j < slotIdx.toNat →
      s.readU8 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.active) = 0 ∨
      s.readU64 (Program.legPtrAt fData (UInt64.ofNat j) + LegOff.marketId) ≠ mid) :
    Program.findLegLoop fData mid 0 s = .ok slotIdx s :=
  findLegLoop_succeeds_from fData mid s slotIdx hSlot hAct hMid hFirst 8 (Nat.le_refl _) (Nat.zero_le _)

private theorem mem_writeU64_zero_inside (s : SvmState) (p x : UInt64)
    (hpNW : p.toNat + 8 ≤ 2 ^ 64) (hLo : p.toNat ≤ x.toNat) (hHi : x.toNat < p.toNat + 8) :
    (s.writeU64 p 0).mem x = 0 := by
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [u64_add_assoc, show (2 : UInt64) + 1 = 3 from rfl, show (4 : UInt64) + 1 = 5 from rfl,
    show (4 : UInt64) + 2 = 6 from rfl, show (6 : UInt64) + 1 = 7 from rfl]
  by_cases h7 : x == p + 7
  · simp [h7]
  · by_cases h6 : x == p + 6
    · simp [h7, h6]
    · by_cases h5 : x == p + 5
      · simp [h7, h6, h5]
      · by_cases h4 : x == p + 4
        · simp [h7, h6, h5, h4]
        · by_cases h3 : x == p + 3
          · simp [h7, h6, h5, h4, h3]
          · by_cases h2 : x == p + 2
            · simp [h7, h6, h5, h4, h3, h2]
            · by_cases h1 : x == p + 1
              · simp [h7, h6, h5, h4, h3, h2, h1]
              · by_cases h0 : x == p
                · simp [h7, h6, h5, h4, h3, h2, h1, h0]
                · exfalso
                  have hOff : ∀ c : UInt64, c.toNat < 8 → (p + c).toNat = p.toNat + c.toNat :=
                    fun c hc => u64_add_toNat_noWrap (by omega)
                  have c0 : x.toNat ≠ p.toNat := fun h => h0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
                  have c1 : x.toNat ≠ p.toNat + 1 := fun h => h1 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hOff 1 (by decide)]; exact h)))
                  have c2 : x.toNat ≠ p.toNat + 2 := fun h => h2 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hOff 2 (by decide)]; exact h)))
                  have c3 : x.toNat ≠ p.toNat + 3 := fun h => h3 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hOff 3 (by decide)]; exact h)))
                  have c4 : x.toNat ≠ p.toNat + 4 := fun h => h4 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hOff 4 (by decide)]; exact h)))
                  have c5 : x.toNat ≠ p.toNat + 5 := fun h => h5 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hOff 5 (by decide)]; exact h)))
                  have c6 : x.toNat ≠ p.toNat + 6 := fun h => h6 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hOff 6 (by decide)]; exact h)))
                  have c7 : x.toNat ≠ p.toNat + 7 := fun h => h7 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hOff 7 (by decide)]; exact h)))
                  omega

private theorem zeroWordsLoop_succeeds :
    ∀ (n : Nat) (base off nWords : UInt64) (s : SvmState),
      nWords.toNat = n → base.toNat + off.toNat + n * 8 < 2 ^ 64 →
      ∃ s', Program.zeroWordsLoop base off nWords s = .ok () s' ∧
        s'.stackSp = s.stackSp ∧
        (∀ x : UInt64, base.toNat + off.toNat ≤ x.toNat → x.toNat < base.toNat + off.toNat + n * 8 → s'.mem x = 0) ∧
        (∀ x : UInt64, x.toNat < base.toNat + off.toNat ∨ base.toNat + off.toNat + n * 8 ≤ x.toNat → s'.mem x = s.mem x) := by
  intro n; induction n with
  | zero =>
    intro base off nWords s hn _
    have hz : nWords = 0 := UInt64.toNat_inj.mp (by rw [hn]; rfl)
    subst hz; unfold Program.zeroWordsLoop; simp only [beq_self_eq_true, ↓reduceDIte]
    exact ⟨s, rfl, rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro base off nWords s hn hNW
    have hne : (nWords == 0) = false := beq_eq_false_iff_ne.mpr (fun hz => by subst hz; simp at hn)
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (nWords - 1).toNat = k := by rw [u64_sub_toNat_noWrap (by omega), hn, h1]; omega
    have hOff8 : (off + 8).toNat = off.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
    have hBaseOff : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    let s1 := s.writeU64 (base + off) 0
    obtain ⟨s2, hRec, hSp, hZero, hOut⟩ := ih base (off + 8) (nWords - 1) s1 hSub (by omega)
    refine ⟨s2, ?_, hSp, ?_, ?_⟩
    · unfold Program.zeroWordsLoop; simp only [hne, Bool.false_eq_true, ↓reduceDIte]
      exact step_st64 hRec
    · intro x hLo hHi
      by_cases hLt : x.toNat < base.toNat + off.toNat + 8
      · rw [hOut x (Or.inl (by omega))]
        exact mem_writeU64_zero_inside s (base + off) x (by omega) (by omega) (by omega)
      · exact hZero x (by omega) (by omega)
    · intro x hSep
      rw [hOut x (hSep.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
      exact mem_writeU64_outside_span s (base + off) x 0 (by omega) fun hin => by
        have := hin.1; have := hin.2; rcases hSep with h | h <;> omega

private theorem freeLegIfEmpty_total {fData slotIdx : UInt64} {s : SvmState}
    (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSlot : slotIdx.toNat < 8) :
    ∃ s', Program.freeLegIfEmpty fData slotIdx s = .ok () s' ∧
      s'.stackSp = s.stackSp ∧
      (∀ x : UInt64, ¬ inSpan fData PflOff.size x → s'.mem x = s.mem x) := by
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hLpN := legPtrAt_u64_eq fData slotIdx hFNW hSlot
  unfold Program.freeLegIfEmpty
  by_cases hAct : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = true
  · by_cases hEmp : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
                     s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
                     s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
                     s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = true
    · obtain ⟨s1, hZ, hSp1, _, hOut1⟩ := zeroWordsLoop_succeeds 13 (Program.legPtrAt fData slotIdx) 0 (PflOff.legStride >>> 3) s
        (by decide) (by have : (0 : UInt64).toNat = 0 := rfl; omega)
      let cnt := s1.readU8 (fData + PflOff.legCount)
      let newCnt := if cnt > 0 then cnt - 1 else 0
      let s2 := s1.writeU8 (fData + PflOff.legCount) newCnt
      refine ⟨s2, step_ld8 (by simp only [hAct, ↓reduceIte]; exact step_ld8 (step_ld64 (step_ld64 (step_ld64 (by
        simp only [hEmp, ↓reduceIte]; exact step_ok hZ (step_ld8 ((storeU8_ok_iff ..).mpr rfl))))))), hSp1, ?_⟩
      intro x hx
      have hCntOff : PflOff.legCount.toNat = 4 := rfl
      have hCntAdd := u64_add_toNat_noWrap (a := fData) (b := PflOff.legCount) (by omega)
      have hNeCnt : x ≠ fData + PflOff.legCount := fun heq => hx ⟨by rw [heq, hCntAdd]; omega, by rw [heq, hCntAdd]; omega⟩
      have hOutLeg : x.toNat < (Program.legPtrAt fData slotIdx).toNat + (0 : UInt64).toNat ∨
                     (Program.legPtrAt fData slotIdx).toNat + (0 : UInt64).toNat + 13 * 8 ≤ x.toNat := by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        by_cases hL : x.toNat < fData.toNat
        · left; omega
        · right; have hGe : fData.toNat + PflOff.size.toNat ≤ x.toNat :=
            Nat.le_of_not_lt fun h2 => hx ⟨Nat.le_of_not_lt hL, h2⟩
          omega
      exact (mem_writeU8_ne s1 _ x newCnt hNeCnt).trans (hOut1 x hOutLeg)
    · have hEmpF : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
                    s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
                    s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
                    s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = false :=
        Bool.eq_false_iff.mpr hEmp
      exact ⟨s, step_ld8 (by simp only [hAct, ↓reduceIte]; exact step_ld8 (step_ld64 (step_ld64 (step_ld64 (by
        simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]; rfl))))), rfl, fun _ _ => rfl⟩
  · have hActF : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = false :=
      Bool.eq_false_iff.mpr hAct
    exact ⟨s, step_ld8 (by simp only [hActF, Bool.false_eq_true, ↓reduceIte]; rfl), rfl, fun _ _ => rfl⟩

private theorem freeLegIfEmpty_clears {fData slotIdx : UInt64} {s : SvmState}
    (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSlot : slotIdx.toNat < 8)
    (hAct : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hSide : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT)
    (hRaw0 : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0)
    (hPnl0 : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) = 0)
    (hLock0 : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) = 0) :
    let lp := Program.legPtrAt fData slotIdx
    let cnt0 := s.readU8 (fData + PflOff.legCount)
    ∃ s', Program.freeLegIfEmpty fData slotIdx s = .ok () s' ∧
      s'.stackSp = s.stackSp ∧
      s'.readU8 (lp + LegOff.active) = 0 ∧
      s'.readU64 (lp + LegOff.posPnl) = 0 ∧
      s'.readU8 (fData + PflOff.legCount) = (if cnt0 > 0 then cnt0 - 1 else 0) ∧
      s'.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) ∧
      (∀ x : UInt64, ¬ inSpan fData PflOff.size x → s'.mem x = s.mem x) := by
  intro lp cnt0
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_u64_eq fData slotIdx hFNW hSlot
  have h0 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨s1, hZ, hSp1, hZero1, hOut1⟩ := zeroWordsLoop_succeeds 13 lp 0 (PflOff.legStride >>> 3) s (by decide) (by omega)
  have hCntOff : PflOff.legCount.toNat = 4 := rfl
  have hCapOff : PflOff.capital.toNat = 88 := rfl
  have hCntAdd := u64_add_toNat_noWrap (a := fData) (b := PflOff.legCount) (by omega)
  have hCapAdd := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by omega)
  have hCntEq : s1.readU8 (fData + PflOff.legCount) = cnt0 := hOut1 (fData + PflOff.legCount) (Or.inl (by omega))
  let newCnt := if cnt0 > 0 then cnt0 - 1 else 0
  let s2 := s1.writeU8 (fData + PflOff.legCount) newCnt
  refine ⟨s2, ?_, hSp1, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Program.freeLegIfEmpty
    refine step_ld8 ?_
    simp only [bne_iff_ne.mpr hAct, ↓reduceIte]
    refine step_ld8 (step_ld64 (step_ld64 (step_ld64 ?_)))
    have hCond : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
                  s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
                  s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
                  s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = true := by
      rw [hSide, hRaw0, hPnl0, hLock0]; rfl
    simp only [hCond, ↓reduceIte]
    exact step_ok hZ (step_ld8 (by rw [hCntEq]; exact (storeU8_ok_iff ..).mpr rfl))
  · have hActAdd : (lp + LegOff.active).toNat = lp.toNat := by have : LegOff.active.toNat = 0 := rfl; rw [u64_add_toNat_noWrap (by omega), this]; omega
    have hNe : lp + LegOff.active ≠ fData + PflOff.legCount := fun h => by have := congrArg UInt64.toNat h; omega
    exact (mem_writeU8_ne s1 _ _ newCnt hNe).trans (hZero1 _ (by omega) (by omega))
  · have hPnlOff : LegOff.posPnl.toNat = 64 := rfl
    have hPnlAdd := u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega)
    have hAll0 : ∀ x : UInt64, inSpan (lp + LegOff.posPnl) 8 x → s2.mem x = 0 := fun x hx => by
      have := hx.1; have := hx.2; have : (8 : UInt64).toNat = 8 := rfl
      have hNe : x ≠ fData + PflOff.legCount := fun h => by have := congrArg UInt64.toNat h; omega
      exact (mem_writeU8_ne s1 _ x newCnt hNe).trans (hZero1 x (by omega) (by omega))
    have hZSt : ∀ x : UInt64, inSpan (lp + LegOff.posPnl) 8 x → s2.mem x = ({ s2 with mem := fun _ => 0 } : SvmState).mem x := hAll0
    rw [readU64_eq_of_memEqRange (by omega) hZSt]
    unfold SvmState.readU64 SvmState.readU32; simp
  · exact mem_writeU8_same s1 (fData + PflOff.legCount) newCnt
  · refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    have := hx.1; have := hx.2; have : (8 : UInt64).toNat = 8 := rfl
    have hNe : x ≠ fData + PflOff.legCount := fun h => by have := congrArg UInt64.toNat h; omega
    exact (mem_writeU8_ne s1 _ x newCnt hNe).trans (hOut1 x (Or.inl (by omega)))
  · intro x hx
    have hNe : x ≠ fData + PflOff.legCount := fun h => hx ⟨by rw [h, hCntAdd]; omega, by rw [h, hCntAdd]; omega⟩
    have hOutLeg : x.toNat < lp.toNat + (0 : UInt64).toNat ∨ lp.toNat + (0 : UInt64).toNat + 13 * 8 ≤ x.toNat := by
      by_cases hL : x.toNat < fData.toNat
      · left; omega
      · right; have hGe : fData.toNat + PflOff.size.toNat ≤ x.toNat := Nat.le_of_not_lt fun h2 => hx ⟨Nat.le_of_not_lt hL, h2⟩; omega
    exact (mem_writeU8_ne s1 _ x newCnt hNe).trans (hOut1 x hOutLeg)

private theorem sweepResolvedDust_writesWithin {dData mData : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) :
    WritesWithin (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x)
      (Program.sweepResolvedDust dData mData) := by
  have : DexOff.size.toNat = 128 := rfl; have : MktOff.size.toNat = 400 := rfl; have : (8 : UInt64).toNat = 8 := rfl
  let R : UInt64 → Prop := fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x
  have hSubD : ∀ (o : UInt64), o.toNat + 8 ≤ 128 → ∀ x, inSpan (dData + o) 8 x → R x := fun o ho x hx => by
    left; have := u64_add_toNat_noWrap (a := dData) (b := o) (by omega); exact ⟨by have := hx.1; omega, by have := hx.2; omega⟩
  have hSubM : ∀ (o : UInt64), o.toNat + 8 ≤ 400 → ∀ x, inSpan (mData + o) 8 x → R x := fun o ho x hx => by
    right; have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega); exact ⟨by have := hx.1; omega, by have := hx.2; omega⟩
  have hStM : ∀ (o v : UInt64), o.toNat + 8 ≤ 400 → WritesWithin R (storeU64 mData o v) := fun o v ho => by
    intro s _ s' hok x hx; rw [storeU64_ok_iff] at hok; subst s'
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    exact mem_writeU64_outside_span s (mData + o) x v (by omega) (fun hin => hx (hSubM o ho x hin))
  have hAddM : ∀ (o d : UInt64), o.toNat + 8 ≤ 400 → WritesWithin R (Program.addU64At mData o d) := fun o d ho =>
    WritesWithin.weaken (hSubM o ho) (writesWithin_prog_addU64At mData o d (by rw [u64_add_toNat_noWrap (by omega)]; omega))
  have hAddD : ∀ (o d : UInt64), o.toNat + 8 ≤ 128 → WritesWithin R (Program.addU64At dData o d) := fun o d ho =>
    WritesWithin.weaken (hSubD o ho) (writesWithin_prog_addU64At dData o d (by rw [u64_add_toNat_noWrap (by omega)]; omega))
  have hSubDAt : ∀ (o d : UInt64), o.toNat + 8 ≤ 128 → WritesWithin R (Program.subU64At dData o d) := fun o d ho =>
    WritesWithin.weaken (hSubD o ho) (writesWithin_prog_subU64At dData o d (by rw [u64_add_toNat_noWrap (by omega)]; omega))
  have hOrph : ∀ hasInsAuth : Bool, WritesWithin R (do
      if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
        storeU64 mData MktOff.insFronted 0
        if !hasInsAuth && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then
          let orphanIns ← loadU64 mData MktOff.insurance
          if orphanIns > 0 then
            storeU64 mData MktOff.insurance 0
            Program.subU64At dData DexOff.totalInsurance orphanIns
            Program.addU64At mData MktOff.rewardAccrued orphanIns
            Program.addU64At dData DexOff.totalRewards orphanIns) := fun _ =>
    WritesWithin.bind (.of_pureM_any R (PureM.loadU8 _ _)) fun _ =>
    WritesWithin.ite _ (fun _ =>
      WritesWithin.bind (hStM MktOff.insFronted 0 (by decide)) fun _ =>
      WritesWithin.bind (.of_pureM_any R (pureM_prog_pubkeyIsZero _)) fun _ =>
      WritesWithin.ite _ (fun _ =>
        WritesWithin.bind (.of_pureM_any R (PureM.loadU64 _ _)) fun _ =>
        WritesWithin.ite _ (fun _ =>
          WritesWithin.bind (hStM MktOff.insurance 0 (by decide)) fun _ =>
          WritesWithin.bind (hSubDAt DexOff.totalInsurance _ (by decide)) fun _ =>
          WritesWithin.bind (hAddM MktOff.rewardAccrued _ (by decide)) fun _ =>
          hAddD DexOff.totalRewards _ (by decide)) (fun _ => .pure R ())) (fun _ => .pure R ())) (fun _ => .pure R ())
  unfold Program.sweepResolvedDust
  exact WritesWithin.bind (.of_pureM_any R (PureM.loadU64 _ _)) fun _ =>
    WritesWithin.ite _ (fun _ =>
      WritesWithin.bind (.of_pureM_any R (pureM_prog_pubkeyIsZero _)) fun zIns =>
      WritesWithin.bind (.of_pureM_any R (PureM.loadU64 _ _)) fun _ =>
      WritesWithin.ite _ (fun _ =>
        WritesWithin.bind (hStM MktOff.realizedPool 0 (by decide)) fun _ =>
        WritesWithin.bind (hSubDAt DexOff.totalResidual _ (by decide)) fun _ =>
        WritesWithin.ite _ (fun _ =>
          WritesWithin.bind (hAddM MktOff.insurance _ (by decide)) fun _ =>
          WritesWithin.bind (hAddD DexOff.totalInsurance _ (by decide)) fun _ => hOrph (!zIns))
          (fun _ => WritesWithin.bind (.of_pureM_any R (pureM_prog_pubkeyIsZero _)) fun _ =>
            WritesWithin.ite _ (fun _ =>
              WritesWithin.bind (hAddM MktOff.rewardAccrued _ (by decide)) fun _ =>
              WritesWithin.bind (hAddD DexOff.totalRewards _ (by decide)) fun _ => hOrph (!zIns))
              (fun _ => WritesWithin.bind (hAddM MktOff.insurance _ (by decide)) fun _ =>
                WritesWithin.bind (hAddD DexOff.totalInsurance _ (by decide)) fun _ => hOrph (!zIns))))
        (fun _ => hOrph (!zIns)))
      (fun _ => .pure R ())

/-- **Stage 4 (`op17_claimResolved_succeeds` — Constructive on Compiled `Program.handleClaimResolved` & `Program.dispatch`)**:
    Whenever a market is resolved (`status = STATUS_RESOLVED`) and portfolio `pfl` holds an active flat leg
    (`active ≠ 0`, `side = SIDE_FLAT`, `rawBasis = 0`, `lockedMm = 0`) at `slotIdx < 8` matching `mkt`,
    executing compiled `Program.handleClaimResolved input s` (and `Program.dispatch input s` on `IxOp.claimResolved`)
    **UNCONDITIONALLY SUCCEEDS**, clearing the leg (`active' = 0`, `posPnl' = 0`), decrementing `pfl.legCount`,
    and crediting the **EXACT** pro-rata payout
      `payout = if resDen == 0 || posPnl == 0 then 0 else mulDivNat posPnl resNum resDen`
    to `pfl.capital`! -/
theorem op17_claimResolved_succeeds {input : Ptr} {s : SvmState}
    {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {slotIdx : UInt64}
    (hParse   : parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s)
    (hSpLo    : 8 ≤ s.stackSp.toNat)
    (hSpHi    : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat)
    (hMktHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hPflHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat)
    (hDNW     : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW     : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hFNW     : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDF  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDisjMF  : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDexWr   : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0)
    (hMktWr   : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hPflWr   : s.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn  : accOwner s dex = readPubkey s progId)
    (hDexLen  : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMag  : s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX)
    (hMktOwn  : accOwner s mkt = readPubkey s progId)
    (hMktLen  : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMktMag  : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hPflOwn  : accOwner s pfl = readPubkey s progId)
    (hPflLen  : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMag  : s.readU32 (AccountView.dataPtr pfl + 0) = MAGIC_PORTFOLIO)
    (hMktDex  : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex))
    (hPflDex  : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hRes     : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
    (hSlot    : slotIdx.toNat < 8)
    (hLegAct  : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0)
    (hLegMid  : s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.marketId) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirst   : ∀ j : Nat, j < slotIdx.toNat →
                  s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.active) = 0 ∨
                  s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.marketId) ≠
                    s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hLegMkt  : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market))
    (hLegFlat : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) = SIDE_FLAT)
    (hLegRaw0 : s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis) = 0)
    (hLegLk0  : s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm) = 0)
    (hPayNoOv : let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
                let posPnl := s.readU64 (lp + LegOff.posPnl)
                let resNum := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedNum)
                let resDen := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedDen)
                0 < resDen.toNat → mulDivNat posPnl.toNat resNum.toNat resDen.toNat < 2 ^ 64)
    (hPayLeR  : let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
                let posPnl := s.readU64 (lp + LegOff.posPnl)
                let resNum := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedNum)
                let resDen := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedDen)
                (if resDen == 0 || posPnl == 0 then 0 else mulDivNat posPnl.toNat resNum.toNat resDen.toNat) ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat)
    (hPnlLeT  : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.totalPosPnl)).toNat)
    (hCapOv   : let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
                let posPnl := s.readU64 (lp + LegOff.posPnl)
                let resNum := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedNum)
                let resDen := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedDen)
                (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
                  (if resDen == 0 || posPnl == 0 then 0 else mulDivNat posPnl.toNat resNum.toNat resDen.toNat) < 2 ^ 64)
    (hTCapOv  : let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
                let posPnl := s.readU64 (lp + LegOff.posPnl)
                let resNum := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedNum)
                let resDen := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedDen)
                (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
                  (if resDen == 0 || posPnl == 0 then 0 else mulDivNat posPnl.toNat resNum.toNat resDen.toNat) < 2 ^ 64)
    (hResGe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat)
    (hInsGe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat)
    (hInsOv   : (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat < 2 ^ 64)
    (hTInsOv  : (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat < 2 ^ 64)
    (hRewOv   : (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat < 2 ^ 64)
    (hTRewOv  : (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat +
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat < 2 ^ 64) :
    let mData  := AccountView.dataPtr mkt
    let fData  := AccountView.dataPtr pfl
    let lp     := Program.legPtrAt fData slotIdx
    let posPnl := s.readU64 (lp + LegOff.posPnl)
    let resNum := s.readU64 (mData + MktOff.resolvedNum)
    let resDen := s.readU64 (mData + MktOff.resolvedDen)
    let cap0   := s.readU64 (fData + PflOff.capital)
    let cnt0   := s.readU8 (fData + PflOff.legCount)
    let payoutNat := if resDen == 0 || posPnl == 0 then 0 else mulDivNat posPnl.toNat resNum.toNat resDen.toNat
    ∃ s', Program.handleClaimResolved input s = .ok () s' ∧
      (∀ n acc0, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
        ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.claimResolved → Program.dispatch input s = .ok () s') ∧
      s'.readU8 (lp + LegOff.active) = 0 ∧
      s'.readU64 (lp + LegOff.posPnl) = 0 ∧
      s'.readU8 (fData + PflOff.legCount) = (if cnt0 > 0 then cnt0 - 1 else 0) ∧
      (s'.readU64 (fData + PflOff.capital)).toNat = cap0.toNat + payoutNat ∧
      s'.readU64 (fData + PflOff.capital) = cap0 + UInt64.ofNat payoutNat ∧
      (0 < posPnl.toNat ∧ 0 < resDen.toNat →
        (s'.readU64 (fData + PflOff.capital)).toNat = cap0.toNat + mulDivNat posPnl.toNat resNum.toNat resDen.toNat) := by
  intro mData fData lp posPnl resNum resDen cap0 cnt0 payoutNat
  let dData := AccountView.dataPtr dex
  have hDHi : STACK_MEM_HI.toNat ≤ dData.toNat := hDexHi
  have hMHi : STACK_MEM_HI.toNat ≤ mData.toNat := hMktHi
  have hFHi : STACK_MEM_HI.toNat ≤ fData.toNat := hPflHi
  have hDNW' : dData.toNat + DexOff.size.toNat < 2 ^ 64 := hDNW
  have hMNW' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hMNW
  have hFNW' : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hFNW
  have hDisjDM' : spansDisjoint dData DexOff.size mData MktOff.size := hDisjDM
  have hDisjDF' : spansDisjoint dData DexOff.size fData PflOff.size := hDisjDF
  have hDisjMF' : spansDisjoint mData MktOff.size fData PflOff.size := hDisjMF
  have hPayLeR' : payoutNat ≤ (s.readU64 (mData + MktOff.realizedPool)).toNat := hPayLeR
  have hPnlLeT' : posPnl.toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat := hPnlLeT
  have hCapOv' : cap0.toNat + payoutNat < 2 ^ 64 := hCapOv
  have hTCapOv' : (s.readU64 (dData + DexOff.totalCapital)).toNat + payoutNat < 2 ^ 64 := hTCapOv
  have hResGe' : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat := hResGe
  have hInsGe' : (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s.readU64 (dData + DexOff.totalInsurance)).toNat := hInsGe
  have hInsOv' : (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat < 2 ^ 64 := hInsOv
  have hTInsOv' : (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat < 2 ^ 64 := hTInsOv
  have hRewOv' : (s.readU64 (mData + MktOff.rewardAccrued)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat + (s.readU64 (mData + MktOff.insurance)).toNat < 2 ^ 64 := hRewOv
  have hTRewOv' : (s.readU64 (dData + DexOff.totalRewards)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat + (s.readU64 (mData + MktOff.insurance)).toNat < 2 ^ 64 := hTRewOv
  have hDSz : DexOff.size.toNat = 128 := rfl
  have hMSz : MktOff.size.toNat = 400 := rfl
  have hFSz : PflOff.size.toNat = 976 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have cTC : DexOff.totalCapital.toNat = 96 := rfl
  have cTR : DexOff.totalResidual.toNat = 112 := rfl
  have cTI : DexOff.totalInsurance.toNat = 104 := rfl
  have cTW : DexOff.totalRewards.toNat = 120 := rfl
  have cRP : MktOff.realizedPool.toNat = 176 := rfl
  have cTP : MktOff.totalPosPnl.toNat = 192 := rfl
  have cPC : PflOff.capital.toNat = 88 := rfl
  have cLC : PflOff.legCount.toNat = 4 := rfl
  have cLA : LegOff.active.toNat = 0 := rfl
  have cLS : LegOff.side.toNat = 1 := rfl
  have cLR : LegOff.rawBasis.toNat = 48 := rfl
  have cLL : LegOff.lockedMm.toNat = 96 := rfl
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_u64_eq fData slotIdx hFNW' hSlot
  have hSlotLt : slotIdx < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hSlot
  have hFind := findLegLoop_succeeds fData (s.readU64 (mData + MktOff.marketId)) s slotIdx hSlot hLegAct hLegMid hFirst
  -- Step 1: Compute `pay` via `if resDen == 0 || posPnl == 0 then pure 0 else mulDiv64 posPnl resNum resDen`:
  have hPayStep : ∃ pay s1,
      (if resDen == 0 || posPnl == 0 then Pure.pure (0 : UInt64) else Math.mulDiv64 posPnl resNum resDen) s = .ok pay s1 ∧
      pay.toNat = payoutNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x) := by
    by_cases hZ : (resDen == 0 || posPnl == 0) = true
    · refine ⟨0, s, ?_, ?_, fun _ _ => rfl⟩
      · simp only [hZ, ↓reduceIte]; rfl
      · dsimp only [payoutNat]; simp only [hZ, ↓reduceIte]; rfl
    · have hZF : (resDen == 0 || posPnl == 0) = false := Bool.eq_false_iff.mpr hZ
      have hDenNe0 : resDen ≠ 0 := fun h => by rw [h] at hZF; simp at hZF
      have hDenPos : 0 < resDen.toNat := Nat.pos_of_ne_zero fun h0 => hDenNe0 (UInt64.toNat_inj.mp h0)
      have hNoOv : posPnl.toNat * resNum.toNat / resDen.toNat < 2 ^ 64 := hPayNoOv hDenPos
      obtain ⟨pay, s1, hMd, hPayN, _, hMem1⟩ := Math.mulDiv64_succeeds posPnl resNum resDen s hDenNe0 hNoOv hSpLo
      refine ⟨pay, s1, by simp only [hZF, Bool.false_eq_true, ↓reduceIte]; exact hMd, ?_, fun x hx =>
        hMem1 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩
      dsimp only [payoutNat]; simp only [hZF, Bool.false_eq_true, ↓reduceIte]; exact hPayN
  obtain ⟨pay, s1, hPayRun, hPayEqNat, hS1Eq⟩ := hPayStep
  have hPayEqU64 : pay = UInt64.ofNat payoutNat := UInt64.toNat_inj.mp (by
    rw [hPayEqNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  have hS1Rd64 : ∀ (b o : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
      s1.readU64 (b + o) = s.readU64 (b + o) := fun b o hb hnw =>
    readU64_of_eqHi hS1Eq (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hS1Rd8 : ∀ (b o : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat < 2 ^ 64 →
      s1.readU8 (b + o) = s.readU8 (b + o) := fun b o hb hnw =>
    hS1Eq (b + o) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  -- Helper: writing a u64 at `(b1 + o1)` preserves any disjoint `(b2 + o2)`
  have hWrOut64 : ∀ (st : SvmState) (b1 o1 v b2 o2 : UInt64),
      b1.toNat + o1.toNat + 8 ≤ 2 ^ 64 → b2.toNat + o2.toNat + 8 ≤ 2 ^ 64 →
      ((b1.toNat + o1.toNat + 8 ≤ b2.toNat + o2.toNat) ∨ (b2.toNat + o2.toNat + 8 ≤ b1.toNat + o1.toNat)) →
      (st.writeU64 (b1 + o1) v).readU64 (b2 + o2) = st.readU64 (b2 + o2) := fun st b1 o1 v b2 o2 h1 h2 hsep => by
    have := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega)
    have := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span st _ x v (by omega) fun hin => by
      have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hsep with h | h <;> omega
  have hWrOut8 : ∀ (st : SvmState) (b1 o1 v b2 o2 : UInt64),
      b1.toNat + o1.toNat + 8 ≤ 2 ^ 64 → b2.toNat + o2.toNat < 2 ^ 64 →
      ((b1.toNat + o1.toNat + 8 ≤ b2.toNat + o2.toNat) ∨ (b2.toNat + o2.toNat < b1.toNat + o1.toNat)) →
      (st.writeU64 (b1 + o1) v).readU8 (b2 + o2) = st.readU8 (b2 + o2) := fun st b1 o1 v b2 o2 h1 h2 hsep => by
    have := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega)
    have := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
    exact mem_writeU64_outside_span st _ _ v (by omega) fun hin => by
      have := hin.1; have := hin.2; rcases hsep with h | h <;> omega
  -- Step 2: `if pay > 0 then ...` (4 u64 updates on rPool, totalResidual, capital, totalCapital):
  have hPayBlock : ∃ s2,
      (∀ {β : Type} (k : Unit → SolanaM β) (r : β) (sEnd : SvmState), k () s2 = .ok r sEnd →
        (if pay > 0 then do
          Program.subU64At mData MktOff.realizedPool pay
          Program.subU64At dData DexOff.totalResidual pay
          Program.addU64At fData PflOff.capital pay
          let __r ← Program.addU64At dData DexOff.totalCapital pay
          k __r
        else k ()) s1 = .ok r sEnd) ∧
      s2.readU64 (fData + PflOff.capital) = cap0 + pay ∧
      s2.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) - pay ∧
      s2.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) - pay ∧
      s2.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) ∧
      s2.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
      s2.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) ∧
      s2.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued) ∧
      s2.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) ∧
      s2.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s2.readU8 (lp + LegOff.side) = SIDE_FLAT ∧
      s2.readU64 (lp + LegOff.rawBasis) = 0 ∧
      s2.readU64 (lp + LegOff.lockedMm) = 0 ∧
      s2.readU8 (fData + PflOff.legCount) = cnt0 := by
    by_cases hPos : pay > 0
    · let u1 := s1.writeU64 (mData + MktOff.realizedPool) (s1.readU64 (mData + MktOff.realizedPool) - pay)
      let u2 := u1.writeU64 (dData + DexOff.totalResidual) (u1.readU64 (dData + DexOff.totalResidual) - pay)
      let u3 := u2.writeU64 (fData + PflOff.capital) (u2.readU64 (fData + PflOff.capital) + pay)
      let u4 := u3.writeU64 (dData + DexOff.totalCapital) (u3.readU64 (dData + DexOff.totalCapital) + pay)
      have hDM : ∀ (od om : UInt64), od.toNat + 8 ≤ 128 → om.toNat + 8 ≤ 400 →
          (dData.toNat + od.toNat + 8 ≤ mData.toNat + om.toNat ∨ mData.toNat + om.toNat + 8 ≤ dData.toNat + od.toNat) :=
        fun _ _ h1 h2 => by rcases hDisjDM' with h | h <;> omega
      have hDF : ∀ (od of : UInt64), od.toNat + 8 ≤ 128 → of.toNat + 8 ≤ 976 →
          (dData.toNat + od.toNat + 8 ≤ fData.toNat + of.toNat ∨ fData.toNat + of.toNat + 8 ≤ dData.toNat + od.toNat) :=
        fun _ _ h1 h2 => by rcases hDisjDF' with h | h <;> omega
      have hMF : ∀ (om of : UInt64), om.toNat + 8 ≤ 400 → of.toNat + 8 ≤ 976 →
          (mData.toNat + om.toNat + 8 ≤ fData.toNat + of.toNat ∨ fData.toNat + of.toNat + 8 ≤ mData.toNat + om.toNat) :=
        fun _ _ h1 h2 => by rcases hDisjMF' with h | h <;> omega
      have h1RP : s1.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) :=
        hS1Rd64 mData MktOff.realizedPool hMHi (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega)
      have hu1TR : u1.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) :=
        (hWrOut64 s1 mData MktOff.realizedPool _ dData DexOff.totalResidual (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega)
          (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega) (Or.symm (hDM _ _ (by decide) (by decide)))).trans
          (hS1Rd64 dData DexOff.totalResidual hDHi (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega))
      have hu2Cap : u2.readU64 (fData + PflOff.capital) = cap0 :=
        (hWrOut64 u1 dData DexOff.totalResidual _ fData PflOff.capital (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega)
          (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) (hDF _ _ (by decide) (by decide))).trans
        ((hWrOut64 s1 mData MktOff.realizedPool _ fData PflOff.capital (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega)
          (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) (hMF _ _ (by decide) (by decide))).trans
          (hS1Rd64 fData PflOff.capital hFHi (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega)))
      have hu3TC : u3.readU64 (dData + DexOff.totalCapital) = s.readU64 (dData + DexOff.totalCapital) :=
        (hWrOut64 u2 fData PflOff.capital _ dData DexOff.totalCapital (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega)
          (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega) (Or.symm (hDF _ _ (by decide) (by decide)))).trans
        ((hWrOut64 u1 dData DexOff.totalResidual _ dData DexOff.totalCapital (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega)
          (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega) (by have : DexOff.totalResidual.toNat = 112 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; omega)).trans
        ((hWrOut64 s1 mData MktOff.realizedPool _ dData DexOff.totalCapital (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega)
          (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega) (Or.symm (hDM _ _ (by decide) (by decide)))).trans
          (hS1Rd64 dData DexOff.totalCapital hDHi (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega))))
      have hKeepMkt : ∀ (om : UInt64), om.toNat + 8 ≤ 400 → (om.toNat + 8 ≤ 176 ∨ 184 ≤ om.toNat) →
          u4.readU64 (mData + om) = s.readU64 (mData + om) := fun om ho hne =>
        (hWrOut64 u3 dData DexOff.totalCapital _ mData om (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega) (by omega) (hDM _ _ (by decide) ho)).trans
        ((hWrOut64 u2 fData PflOff.capital _ mData om (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) (by omega) (Or.symm (hMF _ _ ho (by decide)))).trans
        ((hWrOut64 u1 dData DexOff.totalResidual _ mData om (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega) (by omega) (hDM _ _ (by decide) ho)).trans
        ((hWrOut64 s1 mData MktOff.realizedPool _ mData om (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega) (by omega) (by have : MktOff.realizedPool.toNat = 176 := rfl; omega)).trans
          (hS1Rd64 mData om hMHi (by omega)))))
      have hKeepDex : ∀ (od : UInt64), od.toNat + 8 ≤ 128 →
          (od.toNat + 8 ≤ 96 ∨ (104 ≤ od.toNat ∧ od.toNat + 8 ≤ 112) ∨ 120 ≤ od.toNat) →
          u4.readU64 (dData + od) = s.readU64 (dData + od) := fun od ho hne =>
        (hWrOut64 u3 dData DexOff.totalCapital _ dData od (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega) (by omega) (by have : DexOff.totalCapital.toNat = 96 := rfl; omega)).trans
        ((hWrOut64 u2 fData PflOff.capital _ dData od (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) (by omega) (Or.symm (hDF _ _ ho (by decide)))).trans
        ((hWrOut64 u1 dData DexOff.totalResidual _ dData od (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega) (by omega) (by have : DexOff.totalResidual.toNat = 112 := rfl; omega)).trans
        ((hWrOut64 s1 mData MktOff.realizedPool _ dData od (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega) (by omega) (Or.symm (hDM _ _ ho (by decide)))).trans
          (hS1Rd64 dData od hDHi (by omega)))))
      have hKeepLp8 : ∀ (ol : UInt64), ol.toNat < 104 → u4.readU8 (lp + ol) = s.readU8 (lp + ol) := fun ol ho =>
        (hWrOut8 u3 dData DexOff.totalCapital _ lp ol (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega) (by omega) (by rcases hDisjDF' with h | h <;> omega)).trans
        ((hWrOut8 u2 fData PflOff.capital _ lp ol (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) (by omega) (by have : PflOff.capital.toNat = 88 := rfl; omega)).trans
        ((hWrOut8 u1 dData DexOff.totalResidual _ lp ol (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega) (by omega) (by rcases hDisjDF' with h | h <;> omega)).trans
        ((hWrOut8 s1 mData MktOff.realizedPool _ lp ol (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega) (by omega) (by rcases hDisjMF' with h | h <;> omega)).trans
          (hS1Rd8 lp ol (by omega) (by omega)))))
      have hKeepLp64 : ∀ (ol : UInt64), ol.toNat + 8 ≤ 104 → u4.readU64 (lp + ol) = s.readU64 (lp + ol) := fun ol ho =>
        (hWrOut64 u3 dData DexOff.totalCapital _ lp ol (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega) (by omega) (by rcases hDisjDF' with h | h <;> omega)).trans
        ((hWrOut64 u2 fData PflOff.capital _ lp ol (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) (by omega) (by have : PflOff.capital.toNat = 88 := rfl; omega)).trans
        ((hWrOut64 u1 dData DexOff.totalResidual _ lp ol (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega) (by omega) (by rcases hDisjDF' with h | h <;> omega)).trans
        ((hWrOut64 s1 mData MktOff.realizedPool _ lp ol (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega) (by omega) (by rcases hDisjMF' with h | h <;> omega)).trans
          (hS1Rd64 lp ol (by omega) (by omega)))))
      refine ⟨u4, ?_, ?_, ?_, ?_, hKeepMkt MktOff.totalPosPnl (by decide) (by decide),
        hKeepMkt MktOff.insurance (by decide) (by decide), hKeepDex DexOff.totalInsurance (by decide) (by decide),
        hKeepMkt MktOff.rewardAccrued (by decide) (by decide), hKeepDex DexOff.totalRewards (by decide) (by decide),
        hKeepLp8 LegOff.active (by decide), (hKeepLp8 LegOff.side (by decide)).trans hLegFlat,
        (hKeepLp64 LegOff.rawBasis (by decide)).trans hLegRaw0, (hKeepLp64 LegOff.lockedMm (by decide)).trans hLegLk0, ?_⟩
      · intro β k r sEnd hk; simp only [hPos, ↓reduceIte]
        exact step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [h1RP, hPayEqNat]; exact hPayLeR', rfl⟩)
          (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hu1TR, hPayEqNat]; omega, rfl⟩)
          (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu2Cap, hPayEqNat]; exact hCapOv', rfl⟩)
          (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu3TC, hPayEqNat]; exact hTCapOv', rfl⟩) hk)))
      · exact (hWrOut64 u3 dData DexOff.totalCapital _ fData PflOff.capital (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega)
          (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) (hDF _ _ (by decide) (by decide))).trans
          ((SvmState.readU64_writeU64_same u2 _ _).trans (by rw [hu2Cap]))
      · exact (hWrOut64 u3 dData DexOff.totalCapital _ mData MktOff.realizedPool (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega)
          (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega) (hDM _ _ (by decide) (by decide))).trans
          ((hWrOut64 u2 fData PflOff.capital _ mData MktOff.realizedPool (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega)
            (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega) (Or.symm (hMF _ _ (by decide) (by decide)))).trans
          ((hWrOut64 u1 dData DexOff.totalResidual _ mData MktOff.realizedPool (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega)
            (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega) (hDM _ _ (by decide) (by decide))).trans
          ((SvmState.readU64_writeU64_same s1 _ _).trans (by rw [h1RP]))))
      · exact (hWrOut64 u3 dData DexOff.totalCapital _ dData DexOff.totalResidual (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega)
          (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega) (by have : DexOff.totalCapital.toNat = 96 := rfl; have : DexOff.totalResidual.toNat = 112 := rfl; omega)).trans
          ((hWrOut64 u2 fData PflOff.capital _ dData DexOff.totalResidual (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega)
            (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega) (Or.symm (hDF _ _ (by decide) (by decide)))).trans
          ((SvmState.readU64_writeU64_same u1 _ _).trans (by rw [hu1TR])))
      · exact (hWrOut8 u3 dData DexOff.totalCapital _ fData PflOff.legCount (by have : DexOff.totalCapital.toNat + 8 ≤ 128 := (by decide); omega)
          (by have : PflOff.legCount.toNat < 976 := (by decide); omega) (by rcases hDisjDF' with h | h <;> omega)).trans
          ((hWrOut8 u2 fData PflOff.capital _ fData PflOff.legCount (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega)
            (by have : PflOff.legCount.toNat < 976 := (by decide); omega) (by have : PflOff.capital.toNat = 88 := rfl; have : PflOff.legCount.toNat = 4 := rfl; omega)).trans
          ((hWrOut8 u1 dData DexOff.totalResidual _ fData PflOff.legCount (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega)
            (by have : PflOff.legCount.toNat < 976 := (by decide); omega) (by rcases hDisjDF' with h | h <;> omega)).trans
          ((hWrOut8 s1 mData MktOff.realizedPool _ fData PflOff.legCount (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega)
            (by have : PflOff.legCount.toNat < 976 := (by decide); omega) (by rcases hDisjMF' with h | h <;> omega)).trans
            (hS1Rd8 fData PflOff.legCount hFHi (by have : PflOff.legCount.toNat < 976 := (by decide); omega)))))
    · have hPay0 : pay = 0 := UInt64.toNat_inj.mp (by
        have : (0 : UInt64).toNat = 0 := rfl
        have : ¬ (0 < pay.toNat) := fun hp => hPos (UInt64.lt_iff_toNat_lt.mpr hp); omega)
      refine ⟨s1, fun _ _ _ hk => by simp only [hPos, ↓reduceIte]; exact hk,
        by rw [hPay0, u64_add_0]; exact hS1Rd64 fData PflOff.capital hFHi (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega),
        by rw [hPay0, UInt64.sub_zero]; exact hS1Rd64 mData MktOff.realizedPool hMHi (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega),
        by rw [hPay0, UInt64.sub_zero]; exact hS1Rd64 dData DexOff.totalResidual hDHi (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega),
        hS1Rd64 mData MktOff.totalPosPnl hMHi (by have : MktOff.totalPosPnl.toNat + 8 ≤ 400 := (by decide); omega),
        hS1Rd64 mData MktOff.insurance hMHi (by have : MktOff.insurance.toNat + 8 ≤ 400 := (by decide); omega),
        hS1Rd64 dData DexOff.totalInsurance hDHi (by have : DexOff.totalInsurance.toNat + 8 ≤ 128 := (by decide); omega),
        hS1Rd64 mData MktOff.rewardAccrued hMHi (by have : MktOff.rewardAccrued.toNat + 8 ≤ 400 := (by decide); omega),
        hS1Rd64 dData DexOff.totalRewards hDHi (by have : DexOff.totalRewards.toNat + 8 ≤ 128 := (by decide); omega),
        hS1Rd8 lp LegOff.active (by omega) (by have : LegOff.active.toNat < 104 := (by decide); omega),
        (hS1Rd8 lp LegOff.side (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega)).trans hLegFlat,
        (hS1Rd64 lp LegOff.rawBasis (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega)).trans hLegRaw0,
        (hS1Rd64 lp LegOff.lockedMm (by omega) (by have : LegOff.lockedMm.toNat + 8 ≤ 104 := (by decide); omega)).trans hLegLk0,
        hS1Rd8 fData PflOff.legCount hFHi (by have : PflOff.legCount.toNat < 976 := (by decide); omega)⟩
  obtain ⟨s2, hPayBlkOk, h2Cap, h2RP, h2TR, h2TP, h2Ins, h2TIns, h2Rew, h2TRew, h2Act, h2Side, h2Raw0, h2Lk0, h2Cnt⟩ := hPayBlock
  -- Step 3: `if posPnl > 0 then subU64At mData MktOff.totalPosPnl posPnl`
  have hPnlBlock : ∃ s3,
      (∀ {β : Type} (k : Unit → SolanaM β) (r : β) (sEnd : SvmState), k () s3 = .ok r sEnd →
        (if posPnl > 0 then do
          let __r ← Program.subU64At mData MktOff.totalPosPnl posPnl
          k __r
        else k ()) s2 = .ok r sEnd) ∧
      s3.readU64 (fData + PflOff.capital) = cap0 + pay ∧
      s3.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) - pay ∧
      s3.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) - pay ∧
      s3.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
      s3.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) ∧
      s3.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued) ∧
      s3.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) ∧
      s3.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s3.readU8 (lp + LegOff.side) = SIDE_FLAT ∧
      s3.readU64 (lp + LegOff.rawBasis) = 0 ∧
      s3.readU64 (lp + LegOff.lockedMm) = 0 ∧
      s3.readU8 (fData + PflOff.legCount) = cnt0 := by
    by_cases hP : posPnl > 0
    · let s3 := s2.writeU64 (mData + MktOff.totalPosPnl) (s2.readU64 (mData + MktOff.totalPosPnl) - posPnl)
      have hTPOff : MktOff.totalPosPnl.toNat = 192 := rfl
      refine ⟨s3, fun _ _ _ hk => by simp only [hP, ↓reduceIte]; exact step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [h2TP]; exact hPnlLeT', rfl⟩) hk,
        (hWrOut64 s2 mData MktOff.totalPosPnl _ fData PflOff.capital (by omega) (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) (by rcases hDisjMF' with h | h <;> omega)).trans h2Cap,
        (hWrOut64 s2 mData MktOff.totalPosPnl _ mData MktOff.realizedPool (by omega) (by have : MktOff.realizedPool.toNat + 8 ≤ 400 := (by decide); omega) (by have : MktOff.realizedPool.toNat = 176 := rfl; omega)).trans h2RP,
        (hWrOut64 s2 mData MktOff.totalPosPnl _ dData DexOff.totalResidual (by omega) (by have : DexOff.totalResidual.toNat + 8 ≤ 128 := (by decide); omega) (by rcases hDisjDM' with h | h <;> omega)).trans h2TR,
        (hWrOut64 s2 mData MktOff.totalPosPnl _ mData MktOff.insurance (by omega) (by have : MktOff.insurance.toNat + 8 ≤ 400 := (by decide); omega) (by have : MktOff.insurance.toNat = 184 := rfl; omega)).trans h2Ins,
        (hWrOut64 s2 mData MktOff.totalPosPnl _ dData DexOff.totalInsurance (by omega) (by have : DexOff.totalInsurance.toNat + 8 ≤ 128 := (by decide); omega) (by rcases hDisjDM' with h | h <;> omega)).trans h2TIns,
        (hWrOut64 s2 mData MktOff.totalPosPnl _ mData MktOff.rewardAccrued (by omega) (by have : MktOff.rewardAccrued.toNat + 8 ≤ 400 := (by decide); omega) (by have : MktOff.rewardAccrued.toNat = 304 := rfl; omega)).trans h2Rew,
        (hWrOut64 s2 mData MktOff.totalPosPnl _ dData DexOff.totalRewards (by omega) (by have : DexOff.totalRewards.toNat + 8 ≤ 128 := (by decide); omega) (by rcases hDisjDM' with h | h <;> omega)).trans h2TRew,
        (hWrOut8 s2 mData MktOff.totalPosPnl _ lp LegOff.active (by omega) (by have : LegOff.active.toNat < 104 := (by decide); omega) (by rcases hDisjMF' with h | h <;> omega)).trans h2Act,
        (hWrOut8 s2 mData MktOff.totalPosPnl _ lp LegOff.side (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega) (by rcases hDisjMF' with h | h <;> omega)).trans h2Side,
        (hWrOut64 s2 mData MktOff.totalPosPnl _ lp LegOff.rawBasis (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega) (by rcases hDisjMF' with h | h <;> omega)).trans h2Raw0,
        (hWrOut64 s2 mData MktOff.totalPosPnl _ lp LegOff.lockedMm (by omega) (by have : LegOff.lockedMm.toNat + 8 ≤ 104 := (by decide); omega) (by rcases hDisjMF' with h | h <;> omega)).trans h2Lk0,
        (hWrOut8 s2 mData MktOff.totalPosPnl _ fData PflOff.legCount (by omega) (by have : PflOff.legCount.toNat < 976 := (by decide); omega) (by rcases hDisjMF' with h | h <;> omega)).trans h2Cnt⟩
    · exact ⟨s2, fun _ _ _ hk => by simp only [hP, ↓reduceIte]; exact hk, h2Cap, h2RP, h2TR, h2Ins, h2TIns, h2Rew, h2TRew, h2Act, h2Side, h2Raw0, h2Lk0, h2Cnt⟩
  obtain ⟨s3, hPnlBlkOk, h3Cap, h3RP, h3TR, h3Ins, h3TIns, h3Rew, h3TRew, h3Act, h3Side, h3Raw0, h3Lk0, h3Cnt⟩ := hPnlBlock
  -- Step 4: `storeU64 lp LegOff.posPnl 0` + `freeLegIfEmpty fData slotIdx`:
  let s4 := s3.writeU64 (lp + LegOff.posPnl) 0
  have hLPOff : LegOff.posPnl.toNat = 64 := rfl
  have h4Act : s4.readU8 (lp + LegOff.active) ≠ 0 := by
    rw [hWrOut8 s3 lp LegOff.posPnl 0 lp LegOff.active (by omega) (by have : LegOff.active.toNat < 104 := (by decide); omega) (by have : LegOff.active.toNat = 0 := rfl; omega), h3Act]
    exact hLegAct
  have h4Side : s4.readU8 (lp + LegOff.side) = SIDE_FLAT :=
    (hWrOut8 s3 lp LegOff.posPnl 0 lp LegOff.side (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega) (by have : LegOff.side.toNat = 1 := rfl; omega)).trans h3Side
  have h4Raw0 : s4.readU64 (lp + LegOff.rawBasis) = 0 :=
    (hWrOut64 s3 lp LegOff.posPnl 0 lp LegOff.rawBasis (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega) (by have : LegOff.rawBasis.toNat = 48 := rfl; omega)).trans h3Raw0
  have h4Pnl0 : s4.readU64 (lp + LegOff.posPnl) = 0 := SvmState.readU64_writeU64_same s3 _ 0
  have h4Lk0 : s4.readU64 (lp + LegOff.lockedMm) = 0 :=
    (hWrOut64 s3 lp LegOff.posPnl 0 lp LegOff.lockedMm (by omega) (by have : LegOff.lockedMm.toNat + 8 ≤ 104 := (by decide); omega) (by have : LegOff.lockedMm.toNat = 96 := rfl; omega)).trans h3Lk0
  have h4Cnt : s4.readU8 (fData + PflOff.legCount) = cnt0 :=
    (hWrOut8 s3 lp LegOff.posPnl 0 fData PflOff.legCount (by omega) (by have : PflOff.legCount.toNat < 976 := (by decide); omega) (by have : PflOff.legCount.toNat = 4 := rfl; omega)).trans h3Cnt
  have h4Cap : s4.readU64 (fData + PflOff.capital) = cap0 + pay :=
    (hWrOut64 s3 lp LegOff.posPnl 0 fData PflOff.capital (by omega) (by have : PflOff.capital.toNat + 8 ≤ 976 := (by decide); omega) (by have : PflOff.capital.toNat = 88 := rfl; omega)).trans h3Cap
  obtain ⟨s5, hFreeOk, _, h5Act, h5Pnl, h5Cnt, h5Cap, h5Out⟩ := freeLegIfEmpty_clears hFNW' hSlot h4Act h4Side h4Raw0 h4Pnl0 h4Lk0
  rw [h4Cnt] at h5Cnt; rw [h4Cap] at h5Cap
  -- Step 5: `sweepResolvedDust dData mData` (reads in `s5` on `dData`/`mData` equal those in `s3`!):
  have h5Mkt64 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 → s5.readU64 (mData + o) = s3.readU64 (mData + o) := fun o ho => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => h5Out x fun hf => by
      have := hx.1; have := hx.2; have := hf.1; have := hf.2; rcases hDisjMF' with h | h <;> omega).trans ?_
    exact hWrOut64 s3 lp LegOff.posPnl 0 mData o (by omega) (by omega) (by rcases hDisjMF' with h | h <;> omega)
  have h5Dex64 : ∀ (o : UInt64), o.toNat + 8 ≤ 128 → s5.readU64 (dData + o) = s3.readU64 (dData + o) := fun o ho => by
    have := u64_add_toNat_noWrap (a := dData) (b := o) (by omega)
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => h5Out x fun hf => by
      have := hx.1; have := hx.2; have := hf.1; have := hf.2; rcases hDisjDF' with h | h <;> omega).trans ?_
    exact hWrOut64 s3 lp LegOff.posPnl 0 dData o (by omega) (by omega) (by rcases hDisjDF' with h | h <;> omega)
  have hPayLeRN : pay.toNat ≤ (s.readU64 (mData + MktOff.realizedPool)).toNat := by rw [hPayEqNat]; exact hPayLeR'
  have hPayLeTRN : pay.toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat := Nat.le_trans hPayLeRN hResGe'
  have h5RPSub : (s5.readU64 (mData + MktOff.realizedPool)).toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat - pay.toNat := by
    rw [h5Mkt64 MktOff.realizedPool (by decide), h3RP, u64_sub_toNat_noWrap hPayLeRN]
  have h5TRSub : (s5.readU64 (dData + DexOff.totalResidual)).toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat - pay.toNat := by
    rw [h5Dex64 DexOff.totalResidual (by decide), h3TR, u64_sub_toNat_noWrap hPayLeTRN]
  obtain ⟨s6, hSweepOk, _⟩ := sweepResolvedDust_succeeds hDNW' hMNW' hDisjDM'
    (by rw [h5RPSub, h5TRSub]; omega)
    (by rw [h5Mkt64 MktOff.insurance (by decide), h3Ins, h5Dex64 DexOff.totalInsurance (by decide), h3TIns]; exact hInsGe')
    (by rw [h5Mkt64 MktOff.insurance (by decide), h3Ins, h5RPSub]; omega)
    (by rw [h5Dex64 DexOff.totalInsurance (by decide), h3TIns, h5RPSub]; omega)
    (by rw [h5Mkt64 MktOff.rewardAccrued (by decide), h3Rew, h5RPSub, h5Mkt64 MktOff.insurance (by decide), h3Ins]; omega)
    (by rw [h5Dex64 DexOff.totalRewards (by decide), h3TRew, h5RPSub, h5Mkt64 MktOff.insurance (by decide), h3Ins]; omega)
  have h6PflMem : ∀ x : UInt64, inSpan fData PflOff.size x → s6.mem x = s5.mem x := fun x hx =>
    sweepResolvedDust_writesWithin hDNW' hMNW' s5 () s6 hSweepOk x fun hdm => by
      have := hx.1; have := hx.2
      rcases hdm with hd | hm
      · have := hd.1; have := hd.2; rcases hDisjDF' with h | h <;> omega
      · have := hm.1; have := hm.2; rcases hDisjMF' with h | h <;> omega
  have h6Cap : s6.readU64 (fData + PflOff.capital) = cap0 + pay := by
    have : PflOff.capital.toNat = 88 := rfl
    have := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by omega)
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => h6PflMem x ⟨by have := hx.1; omega, by have := hx.2; omega⟩).trans h5Cap
  have h6CapNat : (s6.readU64 (fData + PflOff.capital)).toNat = cap0.toNat + payoutNat := by
    rw [h6Cap, u64_add_toNat_noWrap (by rw [hPayEqNat]; exact hCapOv'), hPayEqNat]
  have hHandleOk : Program.handleClaimResolved input s = .ok () s6 := by
    unfold Program.handleClaimResolved
    refine step_ok hParse
      (step_ok ((prog_requireWritable_ok_iff dex s s).mpr ⟨hDexWr, rfl⟩)
      (step_ok ((prog_requireWritable_ok_iff mkt s s).mpr ⟨hMktWr, rfl⟩)
      (step_ok ((prog_requireWritable_ok_iff pfl s s).mpr ⟨hPflWr, rfl⟩)
      (step_ok ((prog_checkOwnedMagic_ok_iff dex progId DexOff.size MAGIC_DEX s s).mpr ⟨hDexOwn, hDexLen, hDexMag, rfl⟩)
      (step_ok ((prog_checkOwnedMagic_ok_iff mkt progId MktOff.size MAGIC_MARKET s s).mpr ⟨hMktOwn, hMktLen, hMktMag, rfl⟩)
      (step_ok ((prog_checkOwnedMagic_ok_iff pfl progId PflOff.size MAGIC_PORTFOLIO s s).mpr ⟨hPflOwn, hPflLen, hPflMag, rfl⟩)
      (step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hMktDex, rfl⟩)
      (step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩)
      (step_ld8 (step_req (beq_iff_eq.mpr hRes)
      (step_ld64 (step_ok hFind (step_req (decide_eq_true hSlotLt)
      (step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hLegMkt, rfl⟩)
      (step_ld8 (step_ld64 (step_req (by rw [hLegFlat, hLegRaw0]; rfl)
      (step_ld64 (step_ld64 (step_ld64 ?_))))))))))))))))))))
    have hAfterPay : (do
        have __do_jp := fun (__r : Unit) =>
          have __do_jp := fun (__r : Unit) => do
            storeU64 lp LegOff.posPnl 0
            Program.freeLegIfEmpty fData slotIdx
            Program.sweepResolvedDust dData mData
          if posPnl > 0 then do
            let __r ← Program.subU64At mData MktOff.totalPosPnl posPnl
            __do_jp __r
          else __do_jp ()
        if pay > 0 then do
          Program.subU64At mData MktOff.realizedPool pay
          Program.subU64At dData DexOff.totalResidual pay
          Program.addU64At fData PflOff.capital pay
          let __r ← Program.addU64At dData DexOff.totalCapital pay
          __do_jp __r
        else __do_jp ()) s1 = .ok () s6 :=
      hPayBlkOk _ () s6 (hPnlBlkOk _ () s6 (step_st64 (step_ok hFreeOk hSweepOk)))
    by_cases hZ : (resDen == 0 || posPnl == 0) = true
    · simp only [hZ, ↓reduceIte] at hPayRun
      dsimp only [resDen, posPnl, mData, fData, lp] at hZ
      simp only [hZ, ↓reduceIte]
      exact step_ok hPayRun hAfterPay
    · have hZF : (resDen == 0 || posPnl == 0) = false := Bool.eq_false_iff.mpr hZ
      simp only [hZF, Bool.false_eq_true, ↓reduceIte] at hPayRun
      dsimp only [resDen, posPnl, mData, fData, lp] at hZF
      simp only [hZF, Bool.false_eq_true, ↓reduceIte]
      exact step_ok hPayRun hAfterPay
  refine ⟨s6, hHandleOk, fun n acc0 hIx hIxLen hOp => by rw [(dispatch_eq_of_op hIx hIxLen).2.2.2 hOp]; exact hHandleOk,
    ?_, ?_, ?_, h6CapNat, by rw [h6Cap, hPayEqU64], ?_⟩
  · have : LegOff.active.toNat = 0 := rfl; have := u64_add_toNat_noWrap (a := lp) (b := LegOff.active) (by omega)
    exact (h6PflMem (lp + LegOff.active) ⟨by omega, by omega⟩).trans h5Act
  · have : LegOff.posPnl.toNat = 64 := rfl; have := u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega)
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => h6PflMem x ⟨by have := hx.1; omega, by have := hx.2; omega⟩).trans h5Pnl
  · have : PflOff.legCount.toNat = 4 := rfl; have := u64_add_toNat_noWrap (a := fData) (b := PflOff.legCount) (by omega)
    exact (h6PflMem (fData + PflOff.legCount) ⟨by omega, by omega⟩).trans h5Cnt
  · rintro ⟨hPPos, hDPos⟩
    have hPNe : (posPnl == 0) = false := beq_eq_false_iff_ne.mpr (fun h => by rw [h] at hPPos; exact Nat.lt_irrefl 0 hPPos)
    have hDNe : (resDen == 0) = false := beq_eq_false_iff_ne.mpr (fun h => by rw [h] at hDPos; exact Nat.lt_irrefl 0 hDPos)
    rw [h6CapNat]; dsimp only [payoutNat]; simp [hPNe, hDNe]

/-! ### Stage 2 Constructive Helpers & `op15_forceClosePair_succeeds` -/

/-- Monotonic upper bound on `computeMarginWithFloor eff markP bps minMm` (and its `minMm` active floor)
    for any `eff ≤ rawMax`. -/
def specMarginUpper (rawMax markP bps minMm : UInt64) : Nat :=
  max (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat * bps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat) minMm.toNat

private theorem legEffectiveQty_succeeds {mData lp : Ptr} {s : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAdlLe : (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat) :
    ∃ eff s', Program.legEffectiveQty mData lp s = .ok eff s' ∧
      eff.toNat ≤ (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
      (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT → s.readU64 (lp + LegOff.rawBasis) ≠ 0 →
        eff.toNat = mulDivNat (s.readU64 (lp + LegOff.rawBasis)).toNat
          (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat
          ADL_ONE.toNat) ∧
      s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold Program.legEffectiveQty
  by_cases hFlat : (s.readU8 (lp + LegOff.side) == SIDE_FLAT || s.readU64 (lp + LegOff.rawBasis) == 0) = true
  · refine ⟨0, s, step_ld8 (step_ld64 (by simp only [hFlat, ↓reduceIte]; rfl)),
      Nat.zero_le _, fun hSide hRaw => absurd hFlat (by simp [beq_eq_false_iff_ne.mpr hSide, beq_eq_false_iff_ne.mpr hRaw]),
      by omega, Nat.le_refl _, fun _ _ => rfl⟩
  · have hFlatF : (s.readU8 (lp + LegOff.side) == SIDE_FLAT || s.readU64 (lp + LegOff.rawBasis) == 0) = false :=
      Bool.eq_false_iff.mpr hFlat
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let adl := s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    have hLeRaw : rawB.toNat * adl.toNat / ADL_ONE.toNat ≤ rawB.toNat :=
      MathSpecs.floorMulDiv_le_left rawB.toNat adl.toNat ADL_ONE.toNat hAdlLe
    have hNoOv : rawB.toNat * adl.toNat / ADL_ONE.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hLeRaw rawB.toNat_lt
    obtain ⟨eff, s', hMd, hEffN, hSp, hMem⟩ := Math.mulDiv64_succeeds rawB adl ADL_ONE s (by decide) hNoOv hSpLo
    have hSpB : s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hSp with he | he
      · rw [he]; omega
      · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    exact ⟨eff, s', step_ld8 (step_ld64 (by simp only [hFlatF, Bool.false_eq_true, ↓reduceIte]; exact step_ld64 hMd)),
      by rw [hEffN]; exact hLeRaw, fun _ _ => hEffN, hSpB.1, hSpB.2,
      fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩

private theorem deriveAdlU64_succeeds (oi rawB : UInt64) (s : SvmState)
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ adl s', Program.deriveAdlU64 oi rawB s = .ok adl s' ∧
      adl.toNat ≤ ADL_ONE.toNat ∧
      s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold Program.deriveAdlU64
  by_cases hC : (rawB == 0 || decide (oi ≥ rawB)) = true
  · refine ⟨ADL_ONE, s, by simp only [hC, ↓reduceIte]; rfl, Nat.le_refl _, by omega, Nat.le_refl _, fun _ _ => rfl⟩
  · have hCF : (rawB == 0 || decide (oi ≥ rawB)) = false := Bool.eq_false_iff.mpr hC
    have hRawNe : rawB ≠ 0 := fun h => by rw [h] at hCF; simp at hCF
    have hLt : oi.toNat < rawB.toNat := by
      have hNotGe : ¬ (oi ≥ rawB) := fun hge => by
        have : decide (oi ≥ rawB) = true := decide_eq_true hge
        rw [this] at hCF; simp at hCF
      exact Nat.lt_of_not_ge fun h => hNotGe (UInt64.le_iff_toNat_le.mpr h)
    have hLeOne : ADL_ONE.toNat * oi.toNat / rawB.toNat ≤ ADL_ONE.toNat :=
      MathSpecs.floorMulDiv_le_left ADL_ONE.toNat oi.toNat rawB.toNat (Nat.le_of_lt hLt)
    have hNoOv : ADL_ONE.toNat * oi.toNat / rawB.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hLeOne ADL_ONE.toNat_lt
    obtain ⟨adl, s', hMd, hAdlN, hSp, hMem⟩ := Math.mulDiv64_succeeds ADL_ONE oi rawB s hRawNe hNoOv hSpLo
    have hSpB : s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hSp with he | he
      · rw [he]; omega
      · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    exact ⟨adl, s', by simp only [hCF, Bool.false_eq_true, ↓reduceIte]; exact hMd,
      by rw [hAdlN]; exact hLeOne, hSpB.1, hSpB.2,
      fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩

private theorem proportionalRawRedU64_succeeds (qty rawLeg rawSide oiSide : UInt64) (s : SvmState)
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hQtyPos : 0 < qty.toNat) (hQtyLeOi : qty.toNat ≤ oiSide.toNat)
    (hOiLeRaw : oiSide.toNat ≤ rawSide.toNat)
    (hLegPos : 0 < rawLeg.toNat) (hLegLeRaw : rawLeg.toNat ≤ rawSide.toNat) :
    ∃ red s', Program.proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok red s' ∧
      0 < red.toNat ∧ red.toNat ≤ rawLeg.toNat ∧ red.toNat ≤ rawSide.toNat ∧
      oiSide.toNat - qty.toNat ≤ rawSide.toNat - red.toNat ∧
      s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold Program.proportionalRawRedU64
  have hOiNe : oiSide ≠ 0 := fun h => by rw [h] at hQtyLeOi; change qty.toNat ≤ 0 at hQtyLeOi; omega
  have hRawNe : rawSide ≠ 0 := fun h => by rw [h] at hOiLeRaw; change oiSide.toNat ≤ 0 at hOiLeRaw; omega
  have hZ0 : (oiSide == 0 || rawSide == 0) = false := by
    simp [beq_eq_false_iff_ne.mpr hOiNe, beq_eq_false_iff_ne.mpr hRawNe]
  simp only [hZ0, Bool.false_eq_true, ↓reduceIte]
  by_cases hEq : oiSide == rawSide
  · simp only [hEq, ↓reduceIte]
    have hEqN : oiSide.toNat = rawSide.toNat := congrArg UInt64.toNat (beq_iff_eq.mp hEq)
    let red := if qty < rawLeg then qty else rawLeg
    refine ⟨red, s, rfl, ?_, ?_, ?_, ?_, by omega, Nat.le_refl _, fun _ _ => rfl⟩
    · dsimp only [red]; split <;> omega
    · dsimp only [red]; split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    · dsimp only [red]; split <;> omega
    · dsimp only [red]; split
      · omega
      · have hGe : rawLeg.toNat ≤ qty.toNat := Nat.le_of_not_lt fun h => ‹¬ _› (UInt64.lt_iff_toNat_lt.mpr h)
        omega
  · have hEqF : (oiSide == rawSide) = false := Bool.eq_false_iff.mpr hEq
    simp only [hEqF, Bool.false_eq_true, ↓reduceIte]
    -- Exact algebraic identity: `qty * rawSide ≤ (rawSide - oiSide + qty) * oiSide`
    have hMulLe : qty.toNat * rawSide.toNat ≤ (rawSide.toNat - oiSide.toNat + qty.toNat) * oiSide.toNat := by
      let d := rawSide.toNat - oiSide.toNat
      let e := oiSide.toNat - qty.toNat
      have hr : rawSide.toNat = oiSide.toNat + d := by omega
      have ho : oiSide.toNat = qty.toNat + e := by omega
      have hsub : rawSide.toNat - oiSide.toNat = d := rfl
      rw [hsub, hr, ho, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hcomm : qty.toNat * d = d * qty.toNat := Nat.mul_comm _ _
      omega
    have hOiPos : 0 < oiSide.toNat := by omega
    have hCeilLe : (qty.toNat * rawSide.toNat + oiSide.toNat - 1) / oiSide.toNat ≤ rawSide.toNat - oiSide.toNat + qty.toNat := by
      have h1 : (qty.toNat * rawSide.toNat + oiSide.toNat - 1) / oiSide.toNat ≤
                ((rawSide.toNat - oiSide.toNat + qty.toNat) * oiSide.toNat + oiSide.toNat - 1) / oiSide.toNat :=
        Nat.div_le_div_right (by omega)
      have h2 : ((rawSide.toNat - oiSide.toNat + qty.toNat) * oiSide.toNat + oiSide.toNat - 1) / oiSide.toNat =
                rawSide.toNat - oiSide.toNat + qty.toNat := by
        rw [show (rawSide.toNat - oiSide.toNat + qty.toNat) * oiSide.toNat + oiSide.toNat - 1 =
                oiSide.toNat * (rawSide.toNat - oiSide.toNat + qty.toNat) + (oiSide.toNat - 1) by
              rw [Nat.mul_comm]; omega]
        rw [Nat.mul_add_div hOiPos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      omega
    have hNoOv : (qty.toNat * rawSide.toNat + oiSide.toNat - 1) / oiSide.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hCeilLe (by omega)) rawSide.toNat_lt
    obtain ⟨ceilR, s', hMd, hCeilN, hSp, hMem⟩ := Math.mulDiv64Ceil_succeeds qty rawSide oiSide s hOiNe hNoOv hSpLo
    have hCeilPos : 1 ≤ ceilR.toNat := by
      rw [hCeilN]
      exact MathSpecs.ceilDiv_pos_of_pos (Nat.mul_pos hQtyPos (by omega)) hOiPos
    have hCeilNe0 : (ceilR == 0) = false := beq_eq_false_iff_ne.mpr fun h => by rw [h] at hCeilPos; change 1 ≤ 0 at hCeilPos; omega
    let r1 := if ceilR == 0 then 1 else ceilR
    have hr1Eq : r1 = ceilR := by dsimp only [r1]; simp [hCeilNe0]
    let red := if r1 < rawLeg then r1 else rawLeg
    have hSpB : s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hSp with he | he
      · rw [he]; omega
      · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
    refine ⟨red, s', step_ok hMd rfl, ?_, ?_, ?_, ?_, hSpB.1, hSpB.2,
      fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩
    · dsimp only [red]; rw [hr1Eq]; split <;> omega
    · dsimp only [red]; rw [hr1Eq]; split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    · dsimp only [red]; rw [hr1Eq]; split
      · have := UInt64.lt_iff_toNat_lt.mp ‹_›; omega
      · exact hLegLeRaw
    · dsimp only [red]; rw [hr1Eq]; split
      · omega
      · have hGe : rawLeg.toNat ≤ ceilR.toNat := Nat.le_of_not_lt fun h => ‹¬ _› (UInt64.lt_iff_toNat_lt.mpr h)
        omega

private theorem sideCapAndRedU64_succeeds (oiSide rMktSide rLeg qty : UInt64) (s : SvmState)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hQtyPos : 0 < qty.toNat) (hQtyLeOi : qty.toNat ≤ oiSide.toNat)
    (hOiLeRaw : oiSide.toNat ≤ rMktSide.toNat)
    (hLegPos : 0 < rLeg.toNat) (hLegLeRaw : rLeg.toNat ≤ rMktSide.toNat)
    (hQtyLeCap : qty.toNat ≤
      if oiSide == rMktSide then min rLeg.toNat oiSide.toNat
      else min (mulDivNat rLeg.toNat oiSide.toNat rMktSide.toNat) oiSide.toNat) :
    ∃ red s', Program.sideCapAndRedU64 oiSide rMktSide rLeg qty s = .ok red s' ∧
      0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧ red.toNat ≤ rMktSide.toNat ∧
      oiSide.toNat - qty.toNat ≤ rMktSide.toNat - red.toNat ∧
      s.stackSp.toNat - 16 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hRMktPos : 0 < rMktSide.toNat := by omega
  have hRMktNe : rMktSide ≠ 0 := fun h => by rw [h] at hRMktPos; exact Nat.lt_irrefl 0 hRMktPos
  have hReq1 : (decide (qty <= oiSide) && decide (rLeg > 0) && decide (rMktSide > 0)) = true := by
    have h1 : qty <= oiSide := UInt64.le_iff_toNat_le.mpr hQtyLeOi
    have h2 : rLeg > 0 := UInt64.lt_iff_toNat_lt.mpr hLegPos
    have h3 : rMktSide > 0 := UInt64.lt_iff_toNat_lt.mpr hRMktPos
    simp [h1, h2, h3]
  have hCapStep : ∃ cap sC,
      (∀ {β : Type} (cont : UInt64 → SolanaM β) (r : β) (sEnd : SvmState),
        cont cap sC = .ok r sEnd →
        (if oiSide == rMktSide then do let c ← pure (if rLeg < oiSide then rLeg else oiSide); cont c
         else do let q ← Math.mulDiv64 rLeg oiSide rMktSide; let c ← pure (if q < oiSide then q else oiSide); cont c) s = .ok r sEnd) ∧
      cap.toNat = (if oiSide == rMktSide then min rLeg.toNat oiSide.toNat
                   else min (mulDivNat rLeg.toNat oiSide.toNat rMktSide.toNat) oiSide.toNat) ∧
      s.stackSp.toNat - 8 ≤ sC.stackSp.toNat ∧ sC.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sC.mem x = s.mem x) := by
    by_cases hEq : (oiSide == rMktSide) = true
    · refine ⟨if rLeg < oiSide then rLeg else oiSide, s,
        fun _ _ _ hc => by simp only [hEq, ↓reduceIte]; exact step_ok rfl hc,
        ?_, by omega, Nat.le_refl _, fun _ _ => rfl⟩
      simp only [hEq, ↓reduceIte]; split
      · have := UInt64.lt_iff_toNat_lt.mp ‹_›; omega
      · have : ¬ rLeg.toNat < oiSide.toNat := fun h => ‹¬ _› (UInt64.lt_iff_toNat_lt.mpr h); omega
    · have hEqF : (oiSide == rMktSide) = false := Bool.eq_false_iff.mpr hEq
      have hLe : rLeg.toNat * oiSide.toNat / rMktSide.toNat ≤ rLeg.toNat :=
        MathSpecs.floorMulDiv_le_left rLeg.toNat oiSide.toNat rMktSide.toNat hOiLeRaw
      have hNoOv : rLeg.toNat * oiSide.toNat / rMktSide.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hLe rLeg.toNat_lt
      obtain ⟨c, s1, hMd, hCNat, hSp1, hMem1⟩ := Math.mulDiv64_succeeds rLeg oiSide rMktSide s hRMktNe hNoOv (by omega)
      have hSpB1 : s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
        rcases hSp1 with he | he
        · rw [he]; omega
        · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
      refine ⟨if c < oiSide then c else oiSide, s1,
        fun _ _ _ hc => by simp only [hEqF, Bool.false_eq_true, ↓reduceIte]; exact step_ok hMd (step_ok rfl hc),
        ?_, hSpB1.1, hSpB1.2, fun x hx => hMem1 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩
      simp only [hEqF, Bool.false_eq_true, ↓reduceIte]
      change (if c < oiSide then c else oiSide).toNat = min (rLeg.toNat * oiSide.toNat / rMktSide.toNat) oiSide.toNat
      split
      · have := UInt64.lt_iff_toNat_lt.mp ‹_›; rw [← hCNat]; omega
      · have : ¬ c.toNat < oiSide.toNat := fun h => ‹¬ _› (UInt64.lt_iff_toNat_lt.mpr h); rw [← hCNat]; omega
  obtain ⟨cap, s1, hCapOk, hCapVal, hSp1Lo, hSp1Hi, hMem1⟩ := hCapStep
  have hQtyLeCap' : qty.toNat ≤ cap.toNat := by rw [hCapVal]; exact hQtyLeCap
  obtain ⟨red0, s2, hPropOk, hRed0Pos, hRed0LeLeg, hRed0LeMkt, hOiDiff0, hSp2Lo, hSp2Hi, hMem2⟩ :=
    proportionalRawRedU64_succeeds qty rLeg rMktSide oiSide s1 (by omega) (by omega)
      hQtyPos hQtyLeOi hOiLeRaw hLegPos hLegLeRaw
  let red := if qty == cap then rLeg else red0
  have hRedPos : 0 < red.toNat := by dsimp only [red]; split <;> omega
  have hRedLeLeg : red.toNat ≤ rLeg.toNat := by dsimp only [red]; split <;> omega
  have hRedLeMkt : red.toNat ≤ rMktSide.toNat := by dsimp only [red]; split <;> omega
  have hOiDiff : oiSide.toNat - qty.toNat ≤ rMktSide.toNat - red.toNat := by
    dsimp only [red]; split
    · rename_i hQC
      have hQEqC : qty.toNat = cap.toNat := congrArg UInt64.toNat (beq_iff_eq.mp hQC)
      by_cases hEq : (oiSide == rMktSide) = true
      · have hEqN : oiSide.toNat = rMktSide.toNat := congrArg UInt64.toNat (beq_iff_eq.mp hEq)
        simp only [hEq, ↓reduceIte] at hCapVal
        have : cap.toNat = rLeg.toNat := by omega
        omega
      · have hEqF : (oiSide == rMktSide) = false := Bool.eq_false_iff.mpr hEq
        simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at hCapVal
        have hCapLeOi : mulDivNat rLeg.toNat oiSide.toNat rMktSide.toNat ≤ oiSide.toNat := by
          unfold mulDivNat; exact (Nat.div_le_iff_le_mul_add_pred hRMktPos).mpr (by
            have := Nat.mul_le_mul_right oiSide.toNat hLegLeRaw; omega)
        have hCapEq : cap.toNat = rLeg.toNat * oiSide.toNat / rMktSide.toNat := by
          change cap.toNat = min (rLeg.toNat * oiSide.toNat / rMktSide.toNat) oiSide.toNat at hCapVal
          change rLeg.toNat * oiSide.toNat / rMktSide.toNat ≤ oiSide.toNat at hCapLeOi
          omega
        by_cases hSum : oiSide.toNat + rLeg.toNat ≤ rMktSide.toNat
        · omega
        · let t := oiSide.toNat + rLeg.toNat - rMktSide.toNat
          let d := rMktSide.toNat - oiSide.toNat
          let e := rMktSide.toNat - rLeg.toNat
          have ho : oiSide.toNat = t + e := by omega
          have hr : rLeg.toNat = t + d := by omega
          have hm : rMktSide.toNat = t + d + e := by omega
          have hMul : t * rMktSide.toNat ≤ rLeg.toNat * oiSide.toNat := by
            rw [ho, hr, hm, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have hc : d * t = t * d := Nat.mul_comm d t
            omega
          have htLe : t ≤ rLeg.toNat * oiSide.toNat / rMktSide.toNat := (Nat.le_div_iff_mul_le hRMktPos).mpr hMul
          omega
    · exact hOiDiff0
  refine ⟨red, s2, ?_, hRedPos, hRedLeLeg, hRedLeMkt, hOiDiff, by omega, by omega,
    fun x hx => (hMem2 x (by omega)).trans (hMem1 x hx)⟩
  unfold Program.sideCapAndRedU64
  have hReq2 : decide (qty <= cap) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr hQtyLeCap')
  have hReq3 : (decide (red > 0) && decide (rLeg >= red) && decide (rMktSide >= red)) = true := by
    have h1 : red > 0 := UInt64.lt_iff_toNat_lt.mpr hRedPos
    have h2 : rLeg >= red := UInt64.le_iff_toNat_le.mpr hRedLeLeg
    have h3 : rMktSide >= red := UInt64.le_iff_toNat_le.mpr hRedLeMkt
    simp [h1, h2, h3]
  exact step_req hReq1 (hCapOk _ red s2 (step_req hReq2 (step_ok hPropOk (step_req hReq3 rfl))))

private theorem syncLegMargins_rebalance_succeeds
    {fData lp newMm : UInt64} {s10 : SvmState}
    (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLpLo : fData.toNat + 144 ≤ lp.toNat) (hLpHi : lp.toNat + 104 ≤ fData.toNat + 976)
    (hLkLe : (s10.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s10.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hCapLkOv : (s10.readU64 (fData + PflOff.capital)).toNat + (s10.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    let oldLock := s10.readU64 (lp + LegOff.lockedMm)
    ∃ sFin,
      (if oldLock > newMm then do
          let rel := oldLock - newMm
          storeU64 lp LegOff.lockedMm newMm
          Program.subU64At fData PflOff.totalLockedMm rel
          Program.addU64At fData PflOff.capital rel
       else if newMm > oldLock then do
          let need := newMm - oldLock
          let freeCap ← loadU64 fData PflOff.capital
          let topUp := if need < freeCap then need else freeCap
          if topUp > 0 then do
            storeU64 fData PflOff.capital (freeCap - topUp)
            Program.addU64At fData PflOff.totalLockedMm topUp
            storeU64 lp LegOff.lockedMm (oldLock + topUp)
       else pure ()) s10 = .ok () sFin ∧
      sFin.stackSp = s10.stackSp ∧
      (∀ x : UInt64, ¬ inSpan fData PflOff.size x → sFin.mem x = s10.mem x) ∧
      sFin.readU8 (lp + LegOff.side) = s10.readU8 (lp + LegOff.side) ∧
      sFin.readU64 (lp + LegOff.rawBasis) = s10.readU64 (lp + LegOff.rawBasis) ∧
      sFin.readU64 (fData + PflOff.totalMm) = s10.readU64 (fData + PflOff.totalMm) ∧
      sFin.readU64 (fData + PflOff.totalIm) = s10.readU64 (fData + PflOff.totalIm) ∧
      sFin.readU64 (lp + LegOff.cachedMm) = s10.readU64 (lp + LegOff.cachedMm) ∧
      sFin.readU64 (lp + LegOff.cachedIm) = s10.readU64 (lp + LegOff.cachedIm) ∧
      (sFin.readU64 (lp + LegOff.lockedMm)).toNat ≤ (sFin.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (sFin.readU64 (fData + PflOff.capital)).toNat + (sFin.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s10.readU64 (fData + PflOff.capital)).toNat + (s10.readU64 (fData + PflOff.totalLockedMm)).toNat := by
  intro oldLock
  have hFSz : PflOff.size.toNat = 976 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have cTL : PflOff.totalLockedMm.toNat = 16 := rfl; have cPC : PflOff.capital.toNat = 88 := rfl
  have cTM : PflOff.totalMm.toNat = 96 := rfl; have cTI : PflOff.totalIm.toNat = 104 := rfl
  have cLS : LegOff.side.toNat = 1 := rfl; have cLR : LegOff.rawBasis.toNat = 48 := rfl
  have cCM : LegOff.cachedMm.toNat = 72 := rfl; have cCI : LegOff.cachedIm.toNat = 80 := rfl
  have cLL : LegOff.lockedMm.toNat = 96 := rfl
  have hWrOut64 : ∀ (st : SvmState) (b1 o1 v b2 o2 : UInt64),
      b1.toNat + o1.toNat + 8 ≤ 2 ^ 64 → b2.toNat + o2.toNat + 8 ≤ 2 ^ 64 →
      (b1.toNat + o1.toNat + 8 ≤ b2.toNat + o2.toNat ∨ b2.toNat + o2.toNat + 8 ≤ b1.toNat + o1.toNat) →
      (st.writeU64 (b1 + o1) v).readU64 (b2 + o2) = st.readU64 (b2 + o2) := fun st b1 o1 v b2 o2 h1 h2 hs => by
    have := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega); have := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span st _ x v (by omega) fun hin => by
      have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hs with h | h <;> omega
  have hWrOut8 : ∀ (st : SvmState) (b1 o1 v b2 o2 : UInt64),
      b1.toNat + o1.toNat + 8 ≤ 2 ^ 64 → b2.toNat + o2.toNat < 2 ^ 64 →
      (b1.toNat + o1.toNat + 8 ≤ b2.toNat + o2.toNat ∨ b2.toNat + o2.toNat < b1.toNat + o1.toNat) →
      (st.writeU64 (b1 + o1) v).readU8 (b2 + o2) = st.readU8 (b2 + o2) := fun st b1 o1 v b2 o2 h1 h2 hs => by
    have := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega); have := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
    exact mem_writeU64_outside_span st _ _ v (by omega) fun hin => by have := hin.1; have := hin.2; rcases hs with h | h <;> omega
  have hOldLkLe : oldLock.toNat ≤ (s10.readU64 (fData + PflOff.totalLockedMm)).toNat := hLkLe
  by_cases hGt : oldLock > newMm
  · have hGtN : newMm.toNat < oldLock.toNat := UInt64.lt_iff_toNat_lt.mp hGt
    let rel := oldLock - newMm
    have hRelN : rel.toNat = oldLock.toNat - newMm.toNat := u64_sub_toNat_noWrap (by omega)
    let u1 := s10.writeU64 (lp + LegOff.lockedMm) newMm
    let u2 := u1.writeU64 (fData + PflOff.totalLockedMm) (u1.readU64 (fData + PflOff.totalLockedMm) - rel)
    let u3 := u2.writeU64 (fData + PflOff.capital) (u2.readU64 (fData + PflOff.capital) + rel)
    have hu1TL : u1.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) :=
      hWrOut64 s10 lp LegOff.lockedMm _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)
    have hu2Cap : u2.readU64 (fData + PflOff.capital) = s10.readU64 (fData + PflOff.capital) :=
      (hWrOut64 u1 fData PflOff.totalLockedMm _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
      (hWrOut64 s10 lp LegOff.lockedMm _ fData PflOff.capital (by omega) (by omega) (by omega))
    have hu3Lk : u3.readU64 (lp + LegOff.lockedMm) = newMm :=
      (hWrOut64 u2 fData PflOff.capital _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
      ((hWrOut64 u1 fData PflOff.totalLockedMm _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
        (SvmState.readU64_writeU64_same s10 _ _))
    have hu3TL : u3.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) - rel :=
      (hWrOut64 u2 fData PflOff.capital _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
        ((SvmState.readU64_writeU64_same u1 _ _).trans (by rw [hu1TL]))
    have hu3Cap : u3.readU64 (fData + PflOff.capital) = s10.readU64 (fData + PflOff.capital) + rel :=
      (SvmState.readU64_writeU64_same u2 _ _).trans (by rw [hu2Cap])
    have hU3Keep64 : ∀ (b o : UInt64), b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
        (b.toNat + o.toNat + 8 ≤ fData.toNat + 16 ∨ (fData.toNat + 24 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + 8 ≤ fData.toNat + 88) ∨
         (fData.toNat + 96 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + 8 ≤ lp.toNat + 96) ∨ lp.toNat + 104 ≤ b.toNat + o.toNat) →
        u3.readU64 (b + o) = s10.readU64 (b + o) := fun b o hnw hsep =>
      (hWrOut64 u2 fData PflOff.capital _ b o (by omega) hnw (by omega)).trans
      ((hWrOut64 u1 fData PflOff.totalLockedMm _ b o (by omega) hnw (by omega)).trans
        (hWrOut64 s10 lp LegOff.lockedMm _ b o (by omega) hnw (by omega)))
    refine ⟨u3, ?_, rfl, ?_, ?_, hU3Keep64 lp LegOff.rawBasis (by omega) (by omega),
      hU3Keep64 fData PflOff.totalMm (by omega) (by omega), hU3Keep64 fData PflOff.totalIm (by omega) (by omega),
      hU3Keep64 lp LegOff.cachedMm (by omega) (by omega), hU3Keep64 lp LegOff.cachedIm (by omega) (by omega), ?_, ?_⟩
    · simp only [hGt, ↓reduceIte]
      have hRelN : (oldLock - newMm).toNat = oldLock.toNat - newMm.toNat := u64_sub_toNat_noWrap (by omega)
      exact step_st64 (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hu1TL]; omega, rfl⟩)
        ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu2Cap]; omega, rfl⟩))
    · intro x hnf
      have hW : ∀ (st : SvmState) (b o v : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fData.toNat + 976 →
          (st.writeU64 (b + o) v).mem x = st.mem x := fun st b o v h1 h2 => by
        have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
        exact mem_writeU64_outside_span st _ x v (by omega) fun hin => hnf ⟨by have := hin.1; omega, by have := hin.2; omega⟩
      exact (hW u2 fData PflOff.capital _ (Nat.le_refl _) (by omega)).trans
        ((hW u1 fData PflOff.totalLockedMm _ (Nat.le_refl _) (by omega)).trans (hW s10 lp LegOff.lockedMm _ (by omega) (by omega)))
    · exact (hWrOut8 u2 fData PflOff.capital _ lp LegOff.side (by omega) (by omega) (by omega)).trans
        ((hWrOut8 u1 fData PflOff.totalLockedMm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
        (hWrOut8 s10 lp LegOff.lockedMm _ lp LegOff.side (by omega) (by omega) (by omega)))
    · rw [hu3Lk, hu3TL, u64_sub_toNat_noWrap (by omega)]; omega
    · have hRelN : rel.toNat = oldLock.toNat - newMm.toNat := u64_sub_toNat_noWrap (by omega)
      rw [hu3Cap, hu3TL,
        u64_add_toNat_noWrap (a := s10.readU64 (fData + PflOff.capital)) (b := rel) (by omega),
        u64_sub_toNat_noWrap (a := s10.readU64 (fData + PflOff.totalLockedMm)) (b := rel) (by omega)]; omega
  · by_cases hLt : newMm > oldLock
    · have hLtN : oldLock.toNat < newMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
      let need := newMm - oldLock
      let freeCap := s10.readU64 (fData + PflOff.capital)
      let topUp := if need < freeCap then need else freeCap
      by_cases hTuPos : topUp > 0
      · have hTuLeCap : topUp.toNat ≤ (s10.readU64 (fData + PflOff.capital)).toNat := by
          dsimp only [topUp, freeCap]; split
          · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
          · exact Nat.le_refl _
        let u1 := s10.writeU64 (fData + PflOff.capital) (freeCap - topUp)
        let u2 := u1.writeU64 (fData + PflOff.totalLockedMm) (u1.readU64 (fData + PflOff.totalLockedMm) + topUp)
        let u3 := u2.writeU64 (lp + LegOff.lockedMm) (oldLock + topUp)
        have hu1TL : u1.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) :=
          hWrOut64 s10 fData PflOff.capital _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)
        have hu3Cap : u3.readU64 (fData + PflOff.capital) = s10.readU64 (fData + PflOff.capital) - topUp :=
          (hWrOut64 u2 lp LegOff.lockedMm _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
          ((hWrOut64 u1 fData PflOff.totalLockedMm _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
            (SvmState.readU64_writeU64_same s10 _ _))
        have hu3TL : u3.readU64 (fData + PflOff.totalLockedMm) = s10.readU64 (fData + PflOff.totalLockedMm) + topUp :=
          (hWrOut64 u2 lp LegOff.lockedMm _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
            ((SvmState.readU64_writeU64_same u1 _ _).trans (by rw [hu1TL]))
        have hu3Lk : u3.readU64 (lp + LegOff.lockedMm) = oldLock + topUp := SvmState.readU64_writeU64_same u2 _ _
        have hU3Keep64 : ∀ (b o : UInt64), b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
            (b.toNat + o.toNat + 8 ≤ fData.toNat + 16 ∨ (fData.toNat + 24 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + 8 ≤ fData.toNat + 88) ∨
             (fData.toNat + 96 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + 8 ≤ lp.toNat + 96) ∨ lp.toNat + 104 ≤ b.toNat + o.toNat) →
            u3.readU64 (b + o) = s10.readU64 (b + o) := fun b o hnw hsep =>
          (hWrOut64 u2 lp LegOff.lockedMm _ b o (by omega) hnw (by omega)).trans
          ((hWrOut64 u1 fData PflOff.totalLockedMm _ b o (by omega) hnw (by omega)).trans
            (hWrOut64 s10 fData PflOff.capital _ b o (by omega) hnw (by omega)))
        refine ⟨u3, ?_, rfl, ?_, ?_, hU3Keep64 lp LegOff.rawBasis (by omega) (by omega),
          hU3Keep64 fData PflOff.totalMm (by omega) (by omega), hU3Keep64 fData PflOff.totalIm (by omega) (by omega),
          hU3Keep64 lp LegOff.cachedMm (by omega) (by omega), hU3Keep64 lp LegOff.cachedIm (by omega) (by omega), ?_, ?_⟩
        · simp only [hGt, hLt, ↓reduceIte]
          have hTuLeCap' : (if newMm - oldLock < s10.readU64 (fData + PflOff.capital) then newMm - oldLock else s10.readU64 (fData + PflOff.capital)).toNat ≤ (s10.readU64 (fData + PflOff.capital)).toNat := hTuLeCap
          exact step_ld64 (by dsimp only [topUp, need, freeCap] at hTuPos; simp only [hTuPos, ↓reduceIte]; exact step_st64 (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu1TL]; omega, rfl⟩) ((storeU64_ok_iff ..).mpr rfl)))
        · intro x hnf
          have hW : ∀ (st : SvmState) (b o v : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fData.toNat + 976 →
              (st.writeU64 (b + o) v).mem x = st.mem x := fun st b o v h1 h2 => by
            have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
            exact mem_writeU64_outside_span st _ x v (by omega) fun hin => hnf ⟨by have := hin.1; omega, by have := hin.2; omega⟩
          exact (hW u2 lp LegOff.lockedMm _ (by omega) (by omega)).trans
            ((hW u1 fData PflOff.totalLockedMm _ (Nat.le_refl _) (by omega)).trans (hW s10 fData PflOff.capital _ (Nat.le_refl _) (by omega)))
        · exact (hWrOut8 u2 lp LegOff.lockedMm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
            ((hWrOut8 u1 fData PflOff.totalLockedMm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
            (hWrOut8 s10 fData PflOff.capital _ lp LegOff.side (by omega) (by omega) (by omega)))
        · rw [hu3Lk, hu3TL, u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]; omega
        · rw [hu3Cap, hu3TL, u64_sub_toNat_noWrap hTuLeCap, u64_add_toNat_noWrap (by omega)]; omega
      · refine ⟨s10, by simp only [hGt, hLt, ↓reduceIte]; exact step_ld64 (by dsimp only [topUp, need, freeCap] at hTuPos; simp only [hTuPos, ↓reduceIte]; rfl),
          rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLkLe, rfl⟩
    · refine ⟨s10, by simp only [hGt, hLt, ↓reduceIte]; rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLkLe, rfl⟩

private theorem syncLegMargins_succeeds {mData fData slotIdx curSlot rawMax : UInt64} {s : SvmState}
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFHi : STACK_MEM_HI.toNat ≤ fData.toNat) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (_hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSlot : slotIdx.toNat < 8)
    (hRawLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ≤ rawMax.toNat)
    (hAdlLe : (s.readU64 (mData + if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hNotOv : (rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmOv  : (((rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                (s.readU64 (mData + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hImOv  : (((rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                (s.readU64 (mData + MktOff.imBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hBaseMmOv : let lp := Program.legPtrAt fData slotIdx
                 let totMm := s.readU64 (fData + PflOff.totalMm)
                 let oldMm := s.readU64 (lp + LegOff.cachedMm)
                 let baseMm := if totMm ≥ oldMm then (totMm - oldMm).toNat else 0
                 baseMm + specMarginUpper rawMax (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.mmBps)) (s.readU64 (mData + MktOff.minMm)) < 2 ^ 64)
    (hBaseImOv : let lp := Program.legPtrAt fData slotIdx
                 let totIm := s.readU64 (fData + PflOff.totalIm)
                 let oldIm := s.readU64 (lp + LegOff.cachedIm)
                 let baseIm := if totIm ≥ oldIm then (totIm - oldIm).toNat else 0
                 baseIm + specMarginUpper rawMax (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.imBps)) (s.readU64 (mData + MktOff.minMm)) < 2 ^ 64)
    (hLockLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (hCapLockOv : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    let lp := Program.legPtrAt fData slotIdx
    let baseMm0 := if s.readU64 (fData + PflOff.totalMm) ≥ s.readU64 (lp + LegOff.cachedMm)
                   then (s.readU64 (fData + PflOff.totalMm) - s.readU64 (lp + LegOff.cachedMm)).toNat else 0
    let baseIm0 := if s.readU64 (fData + PflOff.totalIm) ≥ s.readU64 (lp + LegOff.cachedIm)
                   then (s.readU64 (fData + PflOff.totalIm) - s.readU64 (lp + LegOff.cachedIm)).toNat else 0
    ∃ s', Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s' ∧
      s.stackSp.toNat - 40 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan fData PflOff.size x → s'.mem x = s.mem x) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      (if s'.readU64 (fData + PflOff.totalMm) ≥ s'.readU64 (lp + LegOff.cachedMm)
       then (s'.readU64 (fData + PflOff.totalMm) - s'.readU64 (lp + LegOff.cachedMm)).toNat else 0) = baseMm0 ∧
      (if s'.readU64 (fData + PflOff.totalIm) ≥ s'.readU64 (lp + LegOff.cachedIm)
       then (s'.readU64 (fData + PflOff.totalIm) - s'.readU64 (lp + LegOff.cachedIm)).toNat else 0) = baseIm0 ∧
      (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by
  intro lp baseMm0 baseIm0
  have hMSz : MktOff.size.toNat = 400 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_u64_eq fData slotIdx hFNW hSlot
  have cTL : PflOff.totalLockedMm.toNat = 16 := rfl; have cPC : PflOff.capital.toNat = 88 := rfl
  have cTM : PflOff.totalMm.toNat = 96 := rfl; have cTI : PflOff.totalIm.toNat = 104 := rfl
  have cLS : LegOff.side.toNat = 1 := rfl; have cLB : LegOff.bankruptMark.toNat = 2 := rfl; have cLP : LegOff.postOracle.toNat = 3 := rfl
  have cLR : LegOff.rawBasis.toNat = 48 := rfl; have cCM : LegOff.cachedMm.toNat = 72 := rfl; have cCI : LegOff.cachedIm.toNat = 80 := rfl
  have cRS : LegOff.lastRefreshSlot.toNat = 88 := rfl; have cLL : LegOff.lockedMm.toNat = 96 := rfl
  let markP := s.readU64 (mData + MktOff.markPrice)
  let minMm := s.readU64 (mData + MktOff.minMm)
  let mmBps := s.readU64 (mData + MktOff.mmBps)
  let imBps := s.readU64 (mData + MktOff.imBps)
  have hNotOv' : (rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 := hNotOv
  have hMmOv' : (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 := hMmOv
  have hImOv' : (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 := hImOv
  obtain ⟨eff, s1, hEffOk, hEffLeRaw, _, hSp1Lo, hSp1Hi, hMem1⟩ := legEffectiveQty_succeeds (by omega) hSpHi hAdlLe
  have hEffLeMax : eff.toNat ≤ rawMax.toNat := Nat.le_trans hEffLeRaw hRawLe
  have hNotMono : (eff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
                  (rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat :=
    Nat.div_le_div_right (by have := Nat.mul_le_mul_right markP.toNat hEffLeMax; omega)
  have hMmMono : (((eff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ≤
                 (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat :=
    Nat.div_le_div_right (by have := Nat.mul_le_mul_right mmBps.toNat hNotMono; omega)
  have hImMono : (((eff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ≤
                 (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat :=
    Nat.div_le_div_right (by have := Nat.mul_le_mul_right imBps.toNat hNotMono; omega)
  obtain ⟨newMm0, s2, hMmOk, hMmNat, hSp2Lo, hSp2Hi, hMem2, _, _, _⟩ :=
    computeMarginWithFloor_succeeds eff markP mmBps minMm s1 (by omega) (by omega)
      (Nat.lt_of_le_of_lt hNotMono hNotOv') (Nat.lt_of_le_of_lt hMmMono hMmOv')
  obtain ⟨newIm0, s3, hImOk, hImNat, hSp3Lo, hSp3Hi, hMem3, _, _, _⟩ :=
    computeMarginWithFloor_succeeds eff markP imBps minMm s2 (by omega) (by omega)
      (Nat.lt_of_le_of_lt hNotMono hNotOv') (Nat.lt_of_le_of_lt hImMono hImOv')
  have hMem3All : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s3.mem x = s.mem x := fun x hx =>
    (hMem3 x (by omega)).trans ((hMem2 x (by omega)).trans (hMem1 x hx))
  have hMem2All : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s.mem x := fun x hx =>
    (hMem2 x (by omega)).trans (hMem1 x hx)
  have hRdHi : ∀ (st : SvmState) (b o : UInt64), (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s.mem x) →
      STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ 2 ^ 64 → st.readU64 (b + o) = s.readU64 (b + o) :=
    fun _ b o hEq hb hnw => readU64_of_eqHi hEq (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  let side := s.readU8 (lp + LegOff.side); let rawB := s.readU64 (lp + LegOff.rawBasis)
  let isActivePos := side != SIDE_FLAT && rawB > 0
  let newMm := if isActivePos && newMm0 < minMm then minMm else newMm0
  let newIm := if isActivePos && newIm0 < minMm then minMm else newIm0
  have hNewMmLe : newMm.toNat ≤ specMarginUpper rawMax markP mmBps minMm := by
    have h0 : newMm0.toNat ≤ specMarginUpper rawMax markP mmBps minMm := by
      rw [hMmNat]; unfold specMarginWithFloor specMarginUpper; split
      · exact Nat.zero_le _
      · exact Nat.max_le.mpr ⟨Nat.le_trans hMmMono (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    dsimp only [newMm]; split
    · unfold specMarginUpper; exact Nat.le_max_right _ _
    · exact h0
  have hNewImLe : newIm.toNat ≤ specMarginUpper rawMax markP imBps minMm := by
    have h0 : newIm0.toNat ≤ specMarginUpper rawMax markP imBps minMm := by
      rw [hImNat]; unfold specMarginWithFloor specMarginUpper; split
      · exact Nat.zero_le _
      · exact Nat.max_le.mpr ⟨Nat.le_trans hImMono (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    dsimp only [newIm]; split
    · unfold specMarginUpper; exact Nat.le_max_right _ _
    · exact h0
  let totMm := s.readU64 (fData + PflOff.totalMm); let oldMm := s.readU64 (lp + LegOff.cachedMm)
  let totIm := s.readU64 (fData + PflOff.totalIm); let oldIm := s.readU64 (lp + LegOff.cachedIm)
  let baseMm := if totMm >= oldMm then totMm - oldMm else 0
  let baseIm := if totIm >= oldIm then totIm - oldIm else 0
  have hBMmEq : baseMm.toNat = baseMm0 := by dsimp only [baseMm, baseMm0, totMm, oldMm]; split <;> rfl
  have hBImEq : baseIm.toNat = baseIm0 := by dsimp only [baseIm, baseIm0, totIm, oldIm]; split <;> rfl
  have hAddMmOv : baseMm.toNat + newMm.toNat < 2 ^ 64 := by have : baseMm0 + specMarginUpper rawMax markP mmBps minMm < 2 ^ 64 := hBaseMmOv; omega
  have hAddImOv : baseIm.toNat + newIm.toNat < 2 ^ 64 := by have : baseIm0 + specMarginUpper rawMax markP imBps minMm < 2 ^ 64 := hBaseImOv; omega
  have hWrOut64 : ∀ (st : SvmState) (b1 o1 v b2 o2 : UInt64),
      b1.toNat + o1.toNat + 8 ≤ 2 ^ 64 → b2.toNat + o2.toNat + 8 ≤ 2 ^ 64 →
      (b1.toNat + o1.toNat + 8 ≤ b2.toNat + o2.toNat ∨ b2.toNat + o2.toNat + 8 ≤ b1.toNat + o1.toNat) →
      (st.writeU64 (b1 + o1) v).readU64 (b2 + o2) = st.readU64 (b2 + o2) := fun st b1 o1 v b2 o2 h1 h2 hs => by
    have := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega); have := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span st _ x v (by omega) fun hin => by
      have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hs with h | h <;> omega
  have hWr8Out64 : ∀ (st : SvmState) (b1 o1 : UInt64) (v : UInt8) (b2 o2 : UInt64),
      b1.toNat + o1.toNat < 2 ^ 64 → b2.toNat + o2.toNat + 8 ≤ 2 ^ 64 →
      (b1.toNat + o1.toNat < b2.toNat + o2.toNat ∨ b2.toNat + o2.toNat + 8 ≤ b1.toNat + o1.toNat) →
      (st.writeU8 (b1 + o1) v).readU64 (b2 + o2) = st.readU64 (b2 + o2) := fun st b1 o1 v b2 o2 h1 h2 hs => by
    have := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega); have := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU8_ne st _ x v fun heq => by
      have := hx.1; have := hx.2; rw [heq] at *; rcases hs with h | h <;> omega
  have hWrOut8 : ∀ (st : SvmState) (b1 o1 v b2 o2 : UInt64),
      b1.toNat + o1.toNat + 8 ≤ 2 ^ 64 → b2.toNat + o2.toNat < 2 ^ 64 →
      (b1.toNat + o1.toNat + 8 ≤ b2.toNat + o2.toNat ∨ b2.toNat + o2.toNat < b1.toNat + o1.toNat) →
      (st.writeU64 (b1 + o1) v).readU8 (b2 + o2) = st.readU8 (b2 + o2) := fun st b1 o1 v b2 o2 h1 h2 hs => by
    have := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega); have := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
    exact mem_writeU64_outside_span st _ _ v (by omega) fun hin => by have := hin.1; have := hin.2; rcases hs with h | h <;> omega
  have hWr8Out8 : ∀ (st : SvmState) (b1 o1 : UInt64) (v : UInt8) (b2 o2 : UInt64),
      b1.toNat + o1.toNat < 2 ^ 64 → b2.toNat + o2.toNat < 2 ^ 64 →
      b1.toNat + o1.toNat ≠ b2.toNat + o2.toNat →
      (st.writeU8 (b1 + o1) v).readU8 (b2 + o2) = st.readU8 (b2 + o2) := fun st b1 o1 v b2 o2 h1 h2 hne => by
    have := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega); have := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
    exact mem_writeU8_ne st _ _ v fun heq => hne (by have := congrArg UInt64.toNat heq; omega)
  let s4  := s3.writeU64 (fData + PflOff.totalMm) (baseMm + newMm)
  let s5  := s4.writeU64 (fData + PflOff.totalIm) (baseIm + newIm)
  let s6  := s5.writeU64 (lp + LegOff.cachedMm) newMm
  let s7  := s6.writeU64 (lp + LegOff.cachedIm) newIm
  let s8  := s7.writeU64 (lp + LegOff.lastRefreshSlot) curSlot
  let s9  := s8.writeU8  (lp + LegOff.bankruptMark) 0
  let postOrac : UInt8 := if s9.readU64 (mData + MktOff.lastOracleSlot) == curSlot then 1 else 0
  let s10 := s9.writeU8  (lp + LegOff.postOracle) postOrac
  have hS10Out : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan fData PflOff.size x → s10.mem x = s.mem x := fun x hx hnf => by
    have hNe8 : ∀ (b o : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat < fData.toNat + 976 → x ≠ b + o := fun b o h1 h2 heq => by
      apply hnf; have := u64_add_toNat_noWrap (a := b) (b := o) (by omega); exact ⟨by rw [heq]; omega, by rw [heq]; omega⟩
    have hW64 : ∀ (st : SvmState) (b o v : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fData.toNat + 976 →
        (st.writeU64 (b + o) v).mem x = st.mem x := fun st b o v h1 h2 => by
      have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
      exact mem_writeU64_outside_span st _ x v (by omega) fun hin => hnf ⟨by have := hin.1; omega, by have := hin.2; omega⟩
    exact (mem_writeU8_ne s9 _ x _ (hNe8 lp LegOff.postOracle (by omega) (by omega))).trans
      ((mem_writeU8_ne s8 _ x _ (hNe8 lp LegOff.bankruptMark (by omega) (by omega))).trans
      ((hW64 s7 lp LegOff.lastRefreshSlot _ (by omega) (by omega)).trans
      ((hW64 s6 lp LegOff.cachedIm _ (by omega) (by omega)).trans
      ((hW64 s5 lp LegOff.cachedMm _ (by omega) (by omega)).trans
      ((hW64 s4 fData PflOff.totalIm _ (Nat.le_refl _) (by omega)).trans
      ((hW64 s3 fData PflOff.totalMm _ (Nat.le_refl _) (by omega)).trans (hMem3All x hx)))))))
  have h10Side : s10.readU8 (lp + LegOff.side) = side :=
    (hWr8Out8 s9 lp LegOff.postOracle _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWr8Out8 s8 lp LegOff.bankruptMark _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWrOut8 s7 lp LegOff.lastRefreshSlot _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWrOut8 s6 lp LegOff.cachedIm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWrOut8 s5 lp LegOff.cachedMm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWrOut8 s4 fData PflOff.totalIm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
    ((hWrOut8 s3 fData PflOff.totalMm _ lp LegOff.side (by omega) (by omega) (by omega)).trans
      (hMem3All (lp + LegOff.side) (by rw [u64_add_toNat_noWrap (by omega)]; omega))))))))
  have h10RawB : s10.readU64 (lp + LegOff.rawBasis) = rawB :=
    (hWr8Out64 s9 lp LegOff.postOracle _ lp LegOff.rawBasis (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ lp LegOff.rawBasis (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ lp LegOff.rawBasis (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s6 lp LegOff.cachedIm _ lp LegOff.rawBasis (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s5 lp LegOff.cachedMm _ lp LegOff.rawBasis (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s4 fData PflOff.totalIm _ lp LegOff.rawBasis (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s3 fData PflOff.totalMm _ lp LegOff.rawBasis (by omega) (by omega) (by omega)).trans
      (hRdHi s3 lp LegOff.rawBasis hMem3All (by omega) (by omega))))))))
  have h10TotMm : s10.readU64 (fData + PflOff.totalMm) = baseMm + newMm :=
    (hWr8Out64 s9 lp LegOff.postOracle _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s6 lp LegOff.cachedIm _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s5 lp LegOff.cachedMm _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s4 fData PflOff.totalIm _ fData PflOff.totalMm (by omega) (by omega) (by omega)).trans
      (SvmState.readU64_writeU64_same s3 _ _))))))
  have h10TotIm : s10.readU64 (fData + PflOff.totalIm) = baseIm + newIm :=
    (hWr8Out64 s9 lp LegOff.postOracle _ fData PflOff.totalIm (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ fData PflOff.totalIm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ fData PflOff.totalIm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s6 lp LegOff.cachedIm _ fData PflOff.totalIm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s5 lp LegOff.cachedMm _ fData PflOff.totalIm (by omega) (by omega) (by omega)).trans
      (SvmState.readU64_writeU64_same s4 _ _)))))
  have h10CM : s10.readU64 (lp + LegOff.cachedMm) = newMm :=
    (hWr8Out64 s9 lp LegOff.postOracle _ lp LegOff.cachedMm (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ lp LegOff.cachedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ lp LegOff.cachedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s6 lp LegOff.cachedIm _ lp LegOff.cachedMm (by omega) (by omega) (by omega)).trans
      (SvmState.readU64_writeU64_same s5 _ _))))
  have h10CI : s10.readU64 (lp + LegOff.cachedIm) = newIm :=
    (hWr8Out64 s9 lp LegOff.postOracle _ lp LegOff.cachedIm (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ lp LegOff.cachedIm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ lp LegOff.cachedIm (by omega) (by omega) (by omega)).trans
      (SvmState.readU64_writeU64_same s6 _ _)))
  have h10Lk : s10.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
    (hWr8Out64 s9 lp LegOff.postOracle _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s6 lp LegOff.cachedIm _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s5 lp LegOff.cachedMm _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s4 fData PflOff.totalIm _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s3 fData PflOff.totalMm _ lp LegOff.lockedMm (by omega) (by omega) (by omega)).trans
      (hRdHi s3 lp LegOff.lockedMm hMem3All (by omega) (by omega))))))))
  have h10TL : s10.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
    (hWr8Out64 s9 lp LegOff.postOracle _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s6 lp LegOff.cachedIm _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s5 lp LegOff.cachedMm _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s4 fData PflOff.totalIm _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s3 fData PflOff.totalMm _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
      (hRdHi s3 fData PflOff.totalLockedMm hMem3All hFHi (by omega))))))))
  have h10Cap : s10.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
    (hWr8Out64 s9 lp LegOff.postOracle _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
    ((hWr8Out64 s8 lp LegOff.bankruptMark _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s7 lp LegOff.lastRefreshSlot _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s6 lp LegOff.cachedIm _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s5 lp LegOff.cachedMm _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s4 fData PflOff.totalIm _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
    ((hWrOut64 s3 fData PflOff.totalMm _ fData PflOff.capital (by omega) (by omega) (by omega)).trans
      (hRdHi s3 fData PflOff.capital hMem3All hFHi (by omega))))))))
  obtain ⟨sFin, hRebOk, hFinSp, hFinOut10, hFinSide10, hFinRawB10, hFinTotMm10, hFinTotIm10, hFinCM10, hFinCI10, hFinLkLe, hFinCapLk10⟩ :=
    syncLegMargins_rebalance_succeeds (fData := fData) (lp := lp) (newMm := newMm) (s10 := s10)
      hFNW (by omega) (by omega) (by rw [h10Lk, h10TL]; exact hLockLe) (by rw [h10Cap, h10TL]; exact hCapLockOv)
  refine ⟨sFin, ?_, by change s.stackSp.toNat - 40 ≤ sFin.stackSp.toNat; rw [hFinSp]; change _ ≤ s3.stackSp.toNat; omega,
    by rw [hFinSp]; change s3.stackSp.toNat ≤ _; omega,
    fun x hx hnf => (hFinOut10 x hnf).trans (hS10Out x hx hnf),
    hFinSide10.trans h10Side, hFinRawB10.trans h10RawB, ?_, ?_, hFinLkLe, by rw [hFinCapLk10, h10Cap, h10TL]⟩
  · unfold Program.syncLegMargins
    refine step_ld64 (step_ld64 (step_ld8 (step_ld64 (step_ok hEffOk (step_ld64 (step_ld64 (step_ld64 ?_)))))))
    rw [hRdHi s1 mData MktOff.markPrice hMem1 hMHi (by have : MktOff.markPrice.toNat + 8 ≤ 400 := (by decide); omega),
        hRdHi s1 mData MktOff.minMm hMem1 hMHi (by have : MktOff.minMm.toNat + 8 ≤ 400 := (by decide); omega),
        hRdHi s1 mData MktOff.mmBps hMem1 hMHi (by have : MktOff.mmBps.toNat + 8 ≤ 400 := (by decide); omega)]
    refine step_ok hMmOk (step_ld64 ?_)
    rw [hRdHi s2 mData MktOff.imBps hMem2All hMHi (by have : MktOff.imBps.toNat + 8 ≤ 400 := (by decide); omega)]
    refine step_ok hImOk (step_ld64 (step_ld64 ?_))
    rw [hRdHi s3 fData PflOff.totalMm hMem3All hFHi (by omega),
        hRdHi s3 fData PflOff.totalIm hMem3All hFHi (by omega)]
    refine step_ok ((checkedAdd64_ok_iff ..).mpr ⟨hAddMmOv, rfl, u64_add_toNat_noWrap hAddMmOv, rfl⟩)
      (step_ok ((checkedAdd64_ok_iff ..).mpr ⟨hAddImOv, rfl, u64_add_toNat_noWrap hAddImOv, rfl⟩)
      (step_st64 (step_st64 (step_st64 (step_st64 (step_st64 (step_st8 (step_ld64 (step_st8 (step_ld64 hRebOk))))))))))
  · rw [hFinTotMm10, h10TotMm, hFinCM10, h10CM]
    have hGe : baseMm + newMm ≥ newMm := UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hAddMmOv]; omega)
    simp only [hGe, ↓reduceIte]
    rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hGe), u64_add_toNat_noWrap hAddMmOv]; omega
  · rw [hFinTotIm10, h10TotIm, hFinCI10, h10CI]
    have hGe : baseIm + newIm ≥ newIm := UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hAddImOv]; omega)
    simp only [hGe, ↓reduceIte]
    rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hGe), u64_add_toNat_noWrap hAddImOv]; omega

private theorem realizeWinnerPnl_windDown_succeeds {dData mData fData posPnl curSlot : UInt64} {s : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDHi : STACK_MEM_HI.toNat ≤ dData.toNat) (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64)
    (hMHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFHi : STACK_MEM_HI.toNat ≤ fData.toNat) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hWD : s.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)
    (hRawLPos : 0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat)
    (hPnlLeT : posPnl.toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hResGe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (hCapLkOv : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat + posPnl.toNat < 2 ^ 64)
    (hTCapOv : (s.readU64 (dData + DexOff.totalCapital)).toNat + posPnl.toNat < 2 ^ 64) :
    ∃ ret s', Program.realizeWinnerPnl dData mData fData posPnl curSlot false s = .ok ret s' ∧
      s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (mData + MktOff.realizedPool) 8 x → ¬ inSpan (mData + MktOff.totalPosPnl) 8 x →
        ¬ inSpan (dData + DexOff.totalResidual) 8 x → ¬ inSpan (dData + DexOff.totalCapital) 8 x →
        ¬ inSpan (fData + PflOff.capital) 8 x → s'.mem x = s.mem x) ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s'.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat - posPnl.toNat ≤ (s'.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat + posPnl.toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat + posPnl.toNat := by
  have hDSz : DexOff.size.toNat = 128 := rfl; have hMSz : MktOff.size.toNat = 400 := rfl
  have hFSz : PflOff.size.toNat = 976 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have cRP : MktOff.realizedPool.toNat = 176 := rfl; have cTP : MktOff.totalPosPnl.toNat = 192 := rfl
  have cTR : DexOff.totalResidual.toNat = 112 := rfl; have cTC : DexOff.totalCapital.toNat = 96 := rfl
  have cPC : PflOff.capital.toNat = 88 := rfl; have cTL : PflOff.totalLockedMm.toNat = 16 := rfl
  unfold Program.realizeWinnerPnl
  by_cases hP0 : (posPnl == 0) = true
  · refine ⟨0, s, by simp only [hP0, ↓reduceIte]; rfl, by omega, Nat.le_refl _, fun _ _ _ _ _ _ _ => rfl, hResGe, by omega, by omega, by omega⟩
  · have hP0F : (posPnl == 0) = false := Bool.eq_false_iff.mpr hP0
    have hPPos : posPnl > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hP0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp h)))
    let rPool := s.readU64 (mData + MktOff.realizedPool)
    let totPnl := s.readU64 (mData + MktOff.totalPosPnl)
    let defMode := s.readU8 (mData + MktOff.deficitMode)
    by_cases hDef : (defMode != 0) = true
    · have hHasOpen : (s.readU64 (mData + MktOff.rawBasisLong) > 0 || s.readU64 (mData + MktOff.rawBasisShort) > 0) = true := by
        have hGt : s.readU64 (mData + MktOff.rawBasisLong) > 0 := UInt64.lt_iff_toNat_lt.mpr hRawLPos
        simp [hGt]
      refine ⟨posPnl, s, by simp only [hP0F, Bool.false_eq_true, ↓reduceIte]; exact step_ld64 (step_ld64 (step_ld8 (by
        dsimp only [defMode] at hDef; simp only [hDef, Bool.false_and, Bool.or_false, ↓reduceIte]
        exact step_ld64 (step_ld64 (by simp only [hHasOpen, ↓reduceIte]; rfl))))),
        by omega, Nat.le_refl _, fun _ _ _ _ _ _ _ => rfl, hResGe, by omega, by omega, by omega⟩
    · have hDefF : (defMode != 0) = false := Bool.eq_false_iff.mpr hDef
      by_cases hFull : (rPool ≥ totPnl && totPnl > 0) = true
      · have hRGeT : totPnl.toNat ≤ rPool.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hFull).1)
        have hTPos : 0 < totPnl.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hFull).2)
        have hTNe0 : totPnl ≠ 0 := fun h => by rw [h] at hTPos; exact Nat.lt_irrefl 0 hTPos
        have hMinEq : (if rPool < totPnl then rPool else totPnl) = totPnl := by
          have : ¬ (rPool < totPnl) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
          simp [this]
        have hNoOv : posPnl.toNat * totPnl.toNat / totPnl.toNat < 2 ^ 64 := by
          rw [Nat.mul_div_cancel _ hTPos]; exact posPnl.toNat_lt
        obtain ⟨pay, s1, hMd, hPayN, hSp1, hMem1⟩ := Math.mulDiv64_succeeds posPnl totPnl totPnl s hTNe0 hNoOv hSpLo
        have hPayEq : pay = posPnl := UInt64.toNat_inj.mp (by rw [hPayN, Nat.mul_div_cancel _ hTPos])
        rw [hPayEq] at hMd
        have hSp1B : s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
          rcases hSp1 with he | he
          · rw [he]; omega
          · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
        have hS1Hi : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x :=
          fun x hx => hMem1 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))
        have hS1Rd : ∀ (b o : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ 2 ^ 64 → s1.readU64 (b + o) = s.readU64 (b + o) :=
          fun b o hb hnw => readU64_of_eqHi hS1Hi (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
        have hWrOut : ∀ (st : SvmState) (b1 o1 v b2 o2 : UInt64),
            b1.toNat + o1.toNat + 8 ≤ 2 ^ 64 → b2.toNat + o2.toNat + 8 ≤ 2 ^ 64 →
            (b1.toNat + o1.toNat + 8 ≤ b2.toNat + o2.toNat ∨ b2.toNat + o2.toNat + 8 ≤ b1.toNat + o1.toNat) →
            (st.writeU64 (b1 + o1) v).readU64 (b2 + o2) = st.readU64 (b2 + o2) := fun st b1 o1 v b2 o2 h1 h2 hs => by
          have := u64_add_toNat_noWrap (a := b1) (b := o1) (by omega); have := u64_add_toNat_noWrap (a := b2) (b := o2) (by omega)
          exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span st _ x v (by omega) fun hin => by
            have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hs with h | h <;> omega
        let u1 := s1.writeU64 (mData + MktOff.realizedPool) (s1.readU64 (mData + MktOff.realizedPool) - posPnl)
        let u2 := u1.writeU64 (dData + DexOff.totalResidual) (u1.readU64 (dData + DexOff.totalResidual) - posPnl)
        let u3 := u2.writeU64 (fData + PflOff.capital) (u2.readU64 (fData + PflOff.capital) + posPnl)
        let u4 := u3.writeU64 (dData + DexOff.totalCapital) (u3.readU64 (dData + DexOff.totalCapital) + posPnl)
        let u5 := u4.writeU64 (mData + MktOff.totalPosPnl) (u4.readU64 (mData + MktOff.totalPosPnl) - posPnl)
        have h1RP := hS1Rd mData MktOff.realizedPool hMHi (by omega)
        have hu1TR : u1.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) :=
          (hWrOut s1 mData MktOff.realizedPool _ dData DexOff.totalResidual (by omega) (by omega) (by rcases hDisjDM with h | h <;> omega)).trans (hS1Rd dData DexOff.totalResidual hDHi (by omega))
        have hu2Cap : u2.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
          (hWrOut u1 dData DexOff.totalResidual _ fData PflOff.capital (by omega) (by omega) (by rcases hDisjDF with h | h <;> omega)).trans
          ((hWrOut s1 mData MktOff.realizedPool _ fData PflOff.capital (by omega) (by omega) (by rcases hDisjMF with h | h <;> omega)).trans (hS1Rd fData PflOff.capital hFHi (by omega)))
        have hu3TC : u3.readU64 (dData + DexOff.totalCapital) = s.readU64 (dData + DexOff.totalCapital) :=
          (hWrOut u2 fData PflOff.capital _ dData DexOff.totalCapital (by omega) (by omega) (by rcases hDisjDF with h | h <;> omega)).trans
          ((hWrOut u1 dData DexOff.totalResidual _ dData DexOff.totalCapital (by omega) (by omega) (by omega)).trans
          ((hWrOut s1 mData MktOff.realizedPool _ dData DexOff.totalCapital (by omega) (by omega) (by rcases hDisjDM with h | h <;> omega)).trans (hS1Rd dData DexOff.totalCapital hDHi (by omega))))
        have hu4TP : u4.readU64 (mData + MktOff.totalPosPnl) = totPnl :=
          (hWrOut u3 dData DexOff.totalCapital _ mData MktOff.totalPosPnl (by omega) (by omega) (by rcases hDisjDM with h | h <;> omega)).trans
          ((hWrOut u2 fData PflOff.capital _ mData MktOff.totalPosPnl (by omega) (by omega) (by rcases hDisjMF with h | h <;> omega)).trans
          ((hWrOut u1 dData DexOff.totalResidual _ mData MktOff.totalPosPnl (by omega) (by omega) (by rcases hDisjDM with h | h <;> omega)).trans
          ((hWrOut s1 mData MktOff.realizedPool _ mData MktOff.totalPosPnl (by omega) (by omega) (by omega)).trans (hS1Rd mData MktOff.totalPosPnl hMHi (by omega)))))
        have hu5RP : u5.readU64 (mData + MktOff.realizedPool) = rPool - posPnl :=
          (hWrOut u4 mData MktOff.totalPosPnl _ mData MktOff.realizedPool (by omega) (by omega) (by omega)).trans
          ((hWrOut u3 dData DexOff.totalCapital _ mData MktOff.realizedPool (by omega) (by omega) (by rcases hDisjDM with h | h <;> omega)).trans
          ((hWrOut u2 fData PflOff.capital _ mData MktOff.realizedPool (by omega) (by omega) (by rcases hDisjMF with h | h <;> omega)).trans
          ((hWrOut u1 dData DexOff.totalResidual _ mData MktOff.realizedPool (by omega) (by omega) (by rcases hDisjDM with h | h <;> omega)).trans
            ((SvmState.readU64_writeU64_same s1 _ _).trans (by rw [h1RP])))))
        have hu5TR : u5.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) - posPnl :=
          (hWrOut u4 mData MktOff.totalPosPnl _ dData DexOff.totalResidual (by omega) (by omega) (by rcases hDisjDM with h | h <;> omega)).trans
          ((hWrOut u3 dData DexOff.totalCapital _ dData DexOff.totalResidual (by omega) (by omega) (by omega)).trans
          ((hWrOut u2 fData PflOff.capital _ dData DexOff.totalResidual (by omega) (by omega) (by rcases hDisjDF with h | h <;> omega)).trans
            ((SvmState.readU64_writeU64_same u1 _ _).trans (by rw [hu1TR]))))
        have hu5TC : u5.readU64 (dData + DexOff.totalCapital) = s.readU64 (dData + DexOff.totalCapital) + posPnl :=
          (hWrOut u4 mData MktOff.totalPosPnl _ dData DexOff.totalCapital (by omega) (by omega) (by rcases hDisjDM with h | h <;> omega)).trans
            ((SvmState.readU64_writeU64_same u3 _ _).trans (by rw [hu3TC]))
        have hu5Cap : u5.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) + posPnl :=
          (hWrOut u4 mData MktOff.totalPosPnl _ fData PflOff.capital (by omega) (by omega) (by rcases hDisjMF with h | h <;> omega)).trans
          ((hWrOut u3 dData DexOff.totalCapital _ fData PflOff.capital (by omega) (by omega) (by rcases hDisjDF with h | h <;> omega)).trans
            ((SvmState.readU64_writeU64_same u2 _ _).trans (by rw [hu2Cap])))
        have hu5TL : u5.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
          (hWrOut u4 mData MktOff.totalPosPnl _ fData PflOff.totalLockedMm (by omega) (by omega) (by rcases hDisjMF with h | h <;> omega)).trans
          ((hWrOut u3 dData DexOff.totalCapital _ fData PflOff.totalLockedMm (by omega) (by omega) (by rcases hDisjDF with h | h <;> omega)).trans
          ((hWrOut u2 fData PflOff.capital _ fData PflOff.totalLockedMm (by omega) (by omega) (by omega)).trans
          ((hWrOut u1 dData DexOff.totalResidual _ fData PflOff.totalLockedMm (by omega) (by omega) (by rcases hDisjDF with h | h <;> omega)).trans
          ((hWrOut s1 mData MktOff.realizedPool _ fData PflOff.totalLockedMm (by omega) (by omega) (by rcases hDisjMF with h | h <;> omega)).trans (hS1Rd fData PflOff.totalLockedMm hFHi (by omega))))))
        have hu5TP : u5.readU64 (mData + MktOff.totalPosPnl) = totPnl - posPnl :=
          (SvmState.readU64_writeU64_same u4 _ _).trans (by rw [hu4TP])
        have hHcOk : Program.haircutPayoutU64 posPnl rPool totPnl s = .ok posPnl s1 := by
          unfold Program.haircutPayoutU64
          have hRNe0 : rPool ≠ 0 := fun h => by rw [h] at hRGeT; change totPnl.toNat ≤ 0 at hRGeT; omega
          have hZ : (totPnl == 0 || posPnl == 0 || rPool == 0) = false := by
            rw [beq_eq_false_iff_ne.mpr hTNe0, hP0F, beq_eq_false_iff_ne.mpr hRNe0]; rfl
          rw [hZ]; simp only [Bool.false_eq_true, ↓reduceIte, hMinEq]; exact hMd
        have hRGeT' : (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤ (s.readU64 (mData + MktOff.realizedPool)).toNat := hRGeT
        have hPnlLeR : posPnl.toNat ≤ rPool.toNat := by dsimp only [rPool]; omega
        refine ⟨0, u5, ?_, hSp1B.1, hSp1B.2, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hP0F, Bool.false_eq_true, ↓reduceIte]
          refine step_ld64 (step_ld64 (step_ld8 ?_))
          dsimp only [defMode, rPool, totPnl] at hDefF hFull hHcOk
          simp only [hDefF, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hFull]
          refine step_ok hHcOk ?_
          simp only [hPPos, ↓reduceIte]
          exact step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [h1RP]; omega, rfl⟩)
            (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hu1TR]; omega, rfl⟩)
            (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu2Cap]; omega, rfl⟩)
            (step_ok ((prog_addU64At_ok_iff ..).mpr ⟨by rw [hu3TC]; omega, rfl⟩)
            (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hu4TP]; exact hPnlLeT, rfl⟩) rfl))))
        · intro x hx h1 h2 h3 h4 h5
          exact (mem_writeU64_outside_span u4 _ x _ (by rw [u64_add_toNat_noWrap (by omega)]; omega) h2).trans
            ((mem_writeU64_outside_span u3 _ x _ (by rw [u64_add_toNat_noWrap (by omega)]; omega) h4).trans
            ((mem_writeU64_outside_span u2 _ x _ (by rw [u64_add_toNat_noWrap (by omega)]; omega) h5).trans
            ((mem_writeU64_outside_span u1 _ x _ (by rw [u64_add_toNat_noWrap (by omega)]; omega) h3).trans
            ((mem_writeU64_outside_span s1 _ x _ (by rw [u64_add_toNat_noWrap (by omega)]; omega) h1).trans (hS1Hi x hx)))))
        · rw [hu5RP, hu5TR, u64_sub_toNat_noWrap hPnlLeR, u64_sub_toNat_noWrap (by omega)]; dsimp only [rPool]; omega
        · rw [hu5TP, u64_sub_toNat_noWrap hPnlLeT]; exact Nat.le_refl _
        · rw [hu5TC, u64_add_toNat_noWrap (by omega)]; exact Nat.le_refl _
        · rw [hu5Cap, hu5TL, u64_add_toNat_noWrap (by omega)]; omega
      · have hFullF : (rPool ≥ totPnl && totPnl > 0) = false := Bool.eq_false_iff.mpr hFull
        have hNotAct : (s.readU8 (mData + MktOff.status) == STATUS_ACTIVE) = false := by rw [hWD]; rfl
        refine ⟨posPnl, s, ?_, by omega, Nat.le_refl _, fun _ _ _ _ _ _ _ => rfl, hResGe, by omega, by omega, by omega⟩
        simp only [hP0F, Bool.false_eq_true, ↓reduceIte]
        refine step_ld64 (step_ld64 (step_ld8 ?_))
        dsimp only [defMode, rPool, totPnl] at hDefF hFullF
        simp only [hDefF, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hFullF]
        refine step_ok ((loadU16_ok_iff ..).mpr ⟨rfl, rfl⟩) (step_ld64 (step_ld8 (step_ld64 (step_ld64 ?_))))
        simp only [hNotAct, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem settleAndRefreshLeg_windDown_succeeds
    {dData mData fData slotIdx curSlot rawMax : UInt64} {allowBankrupt : Bool} {s : SvmState}
    (hSpLo : 48 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDHi : STACK_MEM_HI.toNat ≤ dData.toNat) (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64)
    (hMHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFHi : STACK_MEM_HI.toNat ≤ fData.toNat) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSlot : slotIdx.toNat < 8)
    (hWD : s.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)
    (hRawLPos : 0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat)
    (hSideNe : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hRawLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ≤ rawMax.toNat)
    (hEntryK : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) =
      s.readU64 (mData + if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    (hAdlLe : (s.readU64 (mData + if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hPnlLeT : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hResGe : (s.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s.readU64 (dData + DexOff.totalResidual)).toNat)
    (hCapLkOv : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat +
      (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat < 2 ^ 64)
    (hTCapOv : (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat < 2 ^ 64)
    (hNotOv : (rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmOv  : (((rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                (s.readU64 (mData + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hImOv  : (((rawMax.toNat * (s.readU64 (mData + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                (s.readU64 (mData + MktOff.imBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hBaseMmOv : let lp := Program.legPtrAt fData slotIdx
                 let baseMm := if s.readU64 (fData + PflOff.totalMm) ≥ s.readU64 (lp + LegOff.cachedMm)
                               then (s.readU64 (fData + PflOff.totalMm) - s.readU64 (lp + LegOff.cachedMm)).toNat else 0
                 baseMm + specMarginUpper rawMax (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.mmBps)) (s.readU64 (mData + MktOff.minMm)) < 2 ^ 64)
    (hBaseImOv : let lp := Program.legPtrAt fData slotIdx
                 let baseIm := if s.readU64 (fData + PflOff.totalIm) ≥ s.readU64 (lp + LegOff.cachedIm)
                               then (s.readU64 (fData + PflOff.totalIm) - s.readU64 (lp + LegOff.cachedIm)).toNat else 0
                 baseIm + specMarginUpper rawMax (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.imBps)) (s.readU64 (mData + MktOff.minMm)) < 2 ^ 64)
    (hLockLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat) :
    let lp := Program.legPtrAt fData slotIdx
    let posPnl := s.readU64 (lp + LegOff.posPnl)
    let baseMm0 := if s.readU64 (fData + PflOff.totalMm) ≥ s.readU64 (lp + LegOff.cachedMm)
                   then (s.readU64 (fData + PflOff.totalMm) - s.readU64 (lp + LegOff.cachedMm)).toNat else 0
    let baseIm0 := if s.readU64 (fData + PflOff.totalIm) ≥ s.readU64 (lp + LegOff.cachedIm)
                   then (s.readU64 (fData + PflOff.totalIm) - s.readU64 (lp + LegOff.cachedIm)).toNat else 0
    ∃ sf s', Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false allowBankrupt s = .ok sf s' ∧
      s.stackSp.toNat - 48 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (mData + MktOff.realizedPool) 8 x → ¬ inSpan (mData + MktOff.totalPosPnl) 8 x →
        ¬ inSpan (dData + DexOff.totalResidual) 8 x → ¬ inSpan (dData + DexOff.totalCapital) 8 x →
        ¬ inSpan fData PflOff.size x → s'.mem x = s.mem x) ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat ≤ (s'.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat - posPnl.toNat ≤ (s'.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat ≤ (s.readU64 (dData + DexOff.totalCapital)).toNat + posPnl.toNat ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      (if s'.readU64 (fData + PflOff.totalMm) ≥ s'.readU64 (lp + LegOff.cachedMm)
       then (s'.readU64 (fData + PflOff.totalMm) - s'.readU64 (lp + LegOff.cachedMm)).toNat else 0) = baseMm0 ∧
      (if s'.readU64 (fData + PflOff.totalIm) ≥ s'.readU64 (lp + LegOff.cachedIm)
       then (s'.readU64 (fData + PflOff.totalIm) - s'.readU64 (lp + LegOff.cachedIm)).toNat else 0) = baseIm0 ∧
      (s'.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
  intro lp posPnl baseMm0 baseIm0
  have hDSz : DexOff.size.toNat = 128 := rfl; have hMSz : MktOff.size.toNat = 400 := rfl
  have hFSz : PflOff.size.toNat = 976 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_u64_eq fData slotIdx hFNW hSlot
  have cEK : LegOff.entryK.toNat = 56 := rfl; have cPP : LegOff.posPnl.toNat = 64 := rfl
  have cPC : PflOff.capital.toNat = 88 := rfl; have cTL : PflOff.totalLockedMm.toNat = 16 := rfl
  have cTM : PflOff.totalMm.toNat = 96 := rfl; have cTI : PflOff.totalIm.toNat = 104 := rfl
  have cRP : MktOff.realizedPool.toNat = 176 := rfl; have cTP : MktOff.totalPosPnl.toNat = 192 := rfl
  have cTR : DexOff.totalResidual.toNat = 112 := rfl; have cTC : DexOff.totalCapital.toNat = 96 := rfl
  let kSide := s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)
  let s1 := s.writeU64 (lp + LegOff.entryK) kSide
  have hS1OutF : ∀ x : UInt64, ¬ inSpan (lp + LegOff.entryK) 8 x → s1.mem x = s.mem x := fun x hx =>
    mem_writeU64_outside_span s _ x kSide (by rw [u64_add_toNat_noWrap (by omega)]; omega) hx
  have hS1Disj64 : ∀ (b o : UInt64), b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
      (b.toNat + o.toNat + 8 ≤ lp.toNat + 56 ∨ lp.toNat + 64 ≤ b.toNat + o.toNat) →
      s1.readU64 (b + o) = s.readU64 (b + o) := fun b o hnw hsep => by
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.entryK) (by omega)
    have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hS1OutF x fun hin => by
      have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hsep with h | h <;> omega
  have hS1Mkt64 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 → s1.readU64 (mData + o) = s.readU64 (mData + o) :=
    fun o ho => hS1Disj64 mData o (by omega) (by rcases hDisjMF with h | h <;> omega)
  have hS1Dex64 : ∀ (o : UInt64), o.toNat + 8 ≤ 128 → s1.readU64 (dData + o) = s.readU64 (dData + o) :=
    fun o ho => hS1Disj64 dData o (by omega) (by rcases hDisjDF with h | h <;> omega)
  have hS1WD : s1.readU8 (mData + MktOff.status) = STATUS_WINDDOWN := by
    have : MktOff.status.toNat = 4 := rfl
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.status) (by omega)
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.entryK) (by omega)
    exact (hS1OutF _ fun hin => by have := hin.1; have := hin.2; rcases hDisjMF with h | h <;> omega).trans hWD
  obtain ⟨posPnl', s2, hRealOk, hSp2Lo, hSp2Hi, hS2Out, h2ResGe, h2TPGe, h2TCLe, h2CapLkLe⟩ :=
    realizeWinnerPnl_windDown_succeeds (dData := dData) (mData := mData) (fData := fData) (posPnl := posPnl) (curSlot := curSlot) (s := s1)
      (by change 8 ≤ s.stackSp.toNat; omega) hSpHi hDHi hDNW hMHi hMNW hFHi hFNW hDisjDM hDisjDF hDisjMF hS1WD
      (by rw [hS1Mkt64 MktOff.rawBasisLong (by decide)]; exact hRawLPos)
      (by rw [hS1Mkt64 MktOff.totalPosPnl (by decide)]; exact hPnlLeT)
      (by rw [hS1Mkt64 MktOff.realizedPool (by decide), hS1Dex64 DexOff.totalResidual (by decide)]; exact hResGe)
      (by rw [hS1Disj64 fData PflOff.capital (by omega) (by omega), hS1Disj64 fData PflOff.totalLockedMm (by omega) (by omega)]; exact hCapLkOv)
      (by rw [hS1Dex64 DexOff.totalCapital (by decide)]; exact hTCapOv)
  change s.stackSp.toNat - 8 ≤ s2.stackSp.toNat at hSp2Lo
  change s2.stackSp.toNat ≤ s.stackSp.toNat at hSp2Hi
  let s3 := s2.writeU64 (lp + LegOff.posPnl) posPnl'
  have hS3Out : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (mData + MktOff.realizedPool) 8 x → ¬ inSpan (mData + MktOff.totalPosPnl) 8 x →
      ¬ inSpan (dData + DexOff.totalResidual) 8 x → ¬ inSpan (dData + DexOff.totalCapital) 8 x →
      ¬ inSpan (fData + PflOff.capital) 8 x → ¬ inSpan (lp + LegOff.entryK) 8 x → ¬ inSpan (lp + LegOff.posPnl) 8 x →
      s3.mem x = s.mem x := fun x hx h1 h2 h3 h4 h5 h6 h7 =>
    (mem_writeU64_outside_span s2 _ x posPnl' (by rw [u64_add_toNat_noWrap (by omega)]; omega) h7).trans
      ((hS2Out x hx h1 h2 h3 h4 h5).trans (hS1OutF x h6))
  have hS3Mkt : ∀ (o : UInt64), o.toNat + 8 ≤ 400 → (o.toNat + 8 ≤ 176 ∨ (184 ≤ o.toNat ∧ o.toNat + 8 ≤ 192) ∨ 200 ≤ o.toNat) →
      s3.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.realizedPool) (by omega)
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.totalPosPnl) (by omega)
    have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalResidual) (by omega)
    have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalCapital) (by omega)
    have := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by omega)
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.entryK) (by omega)
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hS3Out x (by have := hx.1; omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjDM with hd | hd <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjDM with hd | hd <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjMF with hd | hd <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjMF with hd | hd <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjMF with hd | hd <;> omega)
  have hS3PflKeep64 : ∀ (b o : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fData.toNat + 976 →
      (b.toNat + o.toNat + 8 ≤ fData.toNat + 88 ∨ (fData.toNat + 96 ≤ b.toNat + o.toNat ∧ b.toNat + o.toNat + 8 ≤ lp.toNat + 56) ∨
       lp.toNat + 72 ≤ b.toNat + o.toNat) → s3.readU64 (b + o) = s.readU64 (b + o) := fun b o hlo hhi hsep => by
    have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.realizedPool) (by omega)
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.totalPosPnl) (by omega)
    have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalResidual) (by omega)
    have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalCapital) (by omega)
    have := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by omega)
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.entryK) (by omega)
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hS3Out x (by have := hx.1; omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjMF with hd | hd <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjMF with hd | hd <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjDF with hd | hd <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjDF with hd | hd <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
  have hS3Side : s3.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) := by
    have : LegOff.side.toNat = 1 := rfl
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.side) (by omega)
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.realizedPool) (by omega)
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.totalPosPnl) (by omega)
    have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalResidual) (by omega)
    have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalCapital) (by omega)
    have := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by omega)
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.entryK) (by omega)
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega)
    exact hS3Out _ (by omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjMF with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjMF with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjDF with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjDF with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; omega)
      (fun h => by have := h.1; have := h.2; omega)
      (fun h => by have := h.1; have := h.2; omega)
  have hS3RawB : s3.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) :=
    hS3PflKeep64 lp LegOff.rawBasis (by omega) (by have : LegOff.rawBasis.toNat = 48 := rfl; omega) (by have : LegOff.rawBasis.toNat = 48 := rfl; omega)
  have hS3Cap : s3.readU64 (fData + PflOff.capital) = s2.readU64 (fData + PflOff.capital) := by
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega)
    have := u64_add_toNat_noWrap (a := fData) (b := PflOff.capital) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span s2 _ x _ (by omega) fun hin => by
      have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega
  have hS3TL : s3.readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) := by
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega)
    have := u64_add_toNat_noWrap (a := fData) (b := PflOff.totalLockedMm) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span s2 _ x _ (by omega) fun hin => by
      have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega
  have hS3AdlEq : s3.readU64 (mData + if s3.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) =
      s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) := by
    rw [hS3Side]; split
    · exact hS3Mkt MktOff.adlLong (by decide) (by decide)
    · exact hS3Mkt MktOff.adlShort (by decide) (by decide)
  have hS3MP := hS3Mkt MktOff.markPrice (by decide) (by decide)
  have hS3MmB := hS3Mkt MktOff.mmBps (by decide) (by decide)
  have hS3ImB := hS3Mkt MktOff.imBps (by decide) (by decide)
  have hS3MinM := hS3Mkt MktOff.minMm (by decide) (by decide)
  have hS3TotMm := hS3PflKeep64 fData PflOff.totalMm (Nat.le_refl _) (by omega) (by omega)
  have hS3TotIm := hS3PflKeep64 fData PflOff.totalIm (Nat.le_refl _) (by omega) (by omega)
  have hS3CM := hS3PflKeep64 lp LegOff.cachedMm (by omega) (by have : LegOff.cachedMm.toNat = 72 := rfl; omega) (by have : LegOff.cachedMm.toNat = 72 := rfl; omega)
  have hS3CI := hS3PflKeep64 lp LegOff.cachedIm (by omega) (by have : LegOff.cachedIm.toNat = 80 := rfl; omega) (by have : LegOff.cachedIm.toNat = 80 := rfl; omega)
  have hS3Lk := hS3PflKeep64 lp LegOff.lockedMm (by omega) (by have : LegOff.lockedMm.toNat = 96 := rfl; omega) (by have : LegOff.lockedMm.toNat = 96 := rfl; omega)
  have hS3TLs := hS3PflKeep64 fData PflOff.totalLockedMm (Nat.le_refl _) (by omega) (by omega)
  have hS3CapLkOv : (s3.readU64 (fData + PflOff.capital)).toNat + (s3.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
    rw [hS3Cap, hS3TL]
    have h1 := hS1Disj64 fData PflOff.capital (by omega) (by omega)
    have h2 := hS1Disj64 fData PflOff.totalLockedMm (by omega) (by omega)
    have hCapLkOv' : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat + posPnl.toNat < 2 ^ 64 := hCapLkOv
    rw [h1, h2] at h2CapLkLe; omega
  obtain ⟨s4, hSyncOk, hSp4Lo, hSp4Hi, hS4Out, h4Side, h4RawB, h4BMm, h4BIm, h4LkLe, h4CapLk⟩ :=
    syncLegMargins_succeeds (mData := mData) (fData := fData) (slotIdx := slotIdx) (curSlot := curSlot) (rawMax := rawMax) (s := s3)
      (by change 40 ≤ s2.stackSp.toNat; omega) (by change s2.stackSp.toNat ≤ _; omega)
      hMHi hMNW hFHi hFNW hDisjMF hSlot (by rw [hS3RawB]; exact hRawLe) (by rw [hS3AdlEq]; exact hAdlLe)
      (by rw [hS3MP]; exact hNotOv) (by rw [hS3MP, hS3MmB]; exact hMmOv) (by rw [hS3MP, hS3ImB]; exact hImOv)
      (by dsimp only; rw [hS3TotMm, hS3CM, hS3MP, hS3MmB, hS3MinM]; exact hBaseMmOv)
      (by dsimp only; rw [hS3TotIm, hS3CI, hS3MP, hS3ImB, hS3MinM]; exact hBaseImOv)
      (by rw [hS3Lk, hS3TLs]; exact hLockLe) hS3CapLkOv
  have h4MktEq2 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 → s4.readU64 (mData + o) = s2.readU64 (mData + o) := fun o ho => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega)
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => hS4Out x (by have := hx.1; omega) fun hf => by
      have := hx.1; have := hx.2; have := hf.1; have := hf.2; rcases hDisjMF with hd | hd <;> omega).trans ?_
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span s2 _ x _ (by omega) fun hin => by
      have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF with hd | hd <;> omega
  have h4DexEq2 : ∀ (o : UInt64), o.toNat + 8 ≤ 128 → s4.readU64 (dData + o) = s2.readU64 (dData + o) := fun o ho => by
    have := u64_add_toNat_noWrap (a := dData) (b := o) (by omega)
    have := u64_add_toNat_noWrap (a := lp) (b := LegOff.posPnl) (by omega)
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => hS4Out x (by have := hx.1; omega) fun hf => by
      have := hx.1; have := hx.2; have := hf.1; have := hf.2; rcases hDisjDF with hd | hd <;> omega).trans ?_
    exact readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span s2 _ x _ (by omega) fun hin => by
      have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjDF with hd | hd <;> omega
  refine ⟨0, s4, ?_, by change s.stackSp.toNat - 48 ≤ s4.stackSp.toNat; change s2.stackSp.toNat - 40 ≤ s4.stackSp.toNat at hSp4Lo; omega,
    by change s4.stackSp.toNat ≤ s2.stackSp.toNat at hSp4Hi; omega, ?_,
    by rw [h4MktEq2 MktOff.realizedPool (by decide), h4DexEq2 DexOff.totalResidual (by decide)]; exact h2ResGe,
    by rw [h4MktEq2 MktOff.totalPosPnl (by decide)]; rw [hS1Mkt64 MktOff.totalPosPnl (by decide)] at h2TPGe; exact h2TPGe,
    by rw [h4DexEq2 DexOff.totalCapital (by decide)]; rw [hS1Dex64 DexOff.totalCapital (by decide)] at h2TCLe; exact h2TCLe,
    h4Side.trans hS3Side, h4RawB.trans hS3RawB,
    by rw [hS3TotMm, hS3CM] at h4BMm; exact h4BMm,
    by rw [hS3TotIm, hS3CI] at h4BIm; exact h4BIm,
    h4LkLe, by rw [h4CapLk]; exact hS3CapLkOv⟩
  · unfold Program.settleAndRefreshLeg
    have hSideNe' : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT := hSideNe
    have hRawPos' : 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat := hRawPos
    have hCond : (s.readU8 (lp + LegOff.side) != SIDE_FLAT && s.readU64 (lp + LegOff.rawBasis) > 0) = true := by
      have hGt : s.readU64 (lp + LegOff.rawBasis) > 0 := UInt64.lt_iff_toNat_lt.mpr hRawPos'
      simp [bne_iff_ne.mpr hSideNe', hGt]
    refine step_ld8 (step_ld64 (step_ld64 ?_))
    dsimp only [lp] at hCond; simp only [hCond, ↓reduceIte]
    refine step_ld64 (step_ld64 ?_)
    have hNotGt : ¬ (kSide > s.readU64 (lp + LegOff.entryK)) := by rw [hEntryK]; exact Nat.lt_irrefl _
    have hNotLt : ¬ (s.readU64 (lp + LegOff.entryK) > kSide) := by rw [hEntryK]; exact Nat.lt_irrefl _
    dsimp only [kSide, lp] at hNotGt hNotLt
    simp only [hNotGt, hNotLt, ↓reduceIte]
    exact step_st64 (step_ok hRealOk (step_st64 (step_ok hSyncOk rfl)))
  · intro x hx h1 h2 h3 h4 hnf
    have hNotF : ∀ (b o : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fData.toNat + 976 → ¬ inSpan (b + o) 8 x := fun b o hlo hhi hin => by
      have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
      exact hnf ⟨by have := hin.1; omega, by have := hin.2; omega⟩
    exact (hS4Out x hx hnf).trans (hS3Out x hx h1 h2 h3 h4
      (hNotF fData PflOff.capital (Nat.le_refl _) (by omega))
      (hNotF lp LegOff.entryK (by omega) (by omega))
      (hNotF lp LegOff.posPnl (by omega) (by omega)))

private theorem stackSp_writeU64 (s : SvmState) (p v : UInt64) : (s.writeU64 p v).stackSp = s.stackSp := rfl
private theorem stackSp_writeU8  (s : SvmState) (p : UInt64) (v : UInt8) : (s.writeU8 p v).stackSp = s.stackSp := rfl

/-- Bundled arithmetic/overflow bounds required by `syncLegMargins_succeeds` for one leg. -/
private def LegSyncBounds (mData fData slotIdx rawMax : UInt64) (s : SvmState) : Prop :=
  let lp := Program.legPtrAt fData slotIdx
  let markP := s.readU64 (mData + MktOff.markPrice)
  let mmBps := s.readU64 (mData + MktOff.mmBps)
  let imBps := s.readU64 (mData + MktOff.imBps)
  let minMm := s.readU64 (mData + MktOff.minMm)
  let baseMm := if s.readU64 (fData + PflOff.totalMm) ≥ s.readU64 (lp + LegOff.cachedMm)
                then (s.readU64 (fData + PflOff.totalMm) - s.readU64 (lp + LegOff.cachedMm)).toNat else 0
  let baseIm := if s.readU64 (fData + PflOff.totalIm) ≥ s.readU64 (lp + LegOff.cachedIm)
                then (s.readU64 (fData + PflOff.totalIm) - s.readU64 (lp + LegOff.cachedIm)).toNat else 0
  (rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 ∧
  (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 ∧
  (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 ∧
  baseMm + specMarginUpper rawMax markP mmBps minMm < 2 ^ 64 ∧
  baseIm + specMarginUpper rawMax markP imBps minMm < 2 ^ 64 ∧
  (s.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
  (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64

private theorem LegSyncBounds.of_eq {mData fData slotIdx rawMax : UInt64} {s1 s2 : SvmState}
    (hM : ∀ o : UInt64, o.toNat + 8 ≤ 400 → (o.toNat + 8 ≤ 176 ∨ 296 ≤ o.toNat) → s2.readU64 (mData + o) = s1.readU64 (mData + o))
    (hF : ∀ o : UInt64, o.toNat + 8 ≤ 144 → s2.readU64 (fData + o) = s1.readU64 (fData + o))
    (hL : ∀ o : UInt64, 56 ≤ o.toNat → o.toNat + 8 ≤ 104 →
      s2.readU64 (Program.legPtrAt fData slotIdx + o) = s1.readU64 (Program.legPtrAt fData slotIdx + o))
    (h : LegSyncBounds mData fData slotIdx rawMax s1) : LegSyncBounds mData fData slotIdx rawMax s2 := by
  unfold LegSyncBounds at h ⊢; dsimp only at h ⊢
  rw [hM MktOff.markPrice (by decide) (by decide), hM MktOff.mmBps (by decide) (by decide),
      hM MktOff.imBps (by decide) (by decide), hM MktOff.minMm (by decide) (by decide),
      hF PflOff.totalMm (by decide), hF PflOff.totalIm (by decide),
      hF PflOff.totalLockedMm (by decide), hF PflOff.capital (by decide),
      hL LegOff.cachedMm (by decide) (by decide), hL LegOff.cachedIm (by decide) (by decide),
      hL LegOff.lockedMm (by decide) (by decide)]
  exact h

/-- Modular constructive spec for `Program.debitLegRaw`: debits `rawSub` from `slotIdx`,
    optionally flattens `side := SIDE_FLAT` and decrements `activeLegs`, and calls `syncLegMargins`. -/
private theorem debitLegRaw_succeeds
    {mData fData slotIdx rawSub curSlot rawMax : UInt64} {minAct : Nat} {s : SvmState}
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFHi : STACK_MEM_HI.toNat ≤ fData.toNat) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSlot : slotIdx.toNat < 8)
    (hSubLe : rawSub.toNat ≤ (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hRawLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ≤ rawMax.toNat)
    (hMinAct : 1 ≤ minAct)
    (hActGe : minAct ≤ (s.readU64 (mData + MktOff.activeLegs)).toNat)
    (hAdlLe : ∀ sideU : UInt8,
      (s.readU64 (mData + if sideU == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hSyncB : LegSyncBounds mData fData slotIdx rawMax s) :
    ∃ s', Program.debitLegRaw mData fData slotIdx rawSub curSlot s = .ok () s' ∧
      s.stackSp.toNat - 40 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      minAct - 1 ≤ (s'.readU64 (mData + MktOff.activeLegs)).toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan fData PflOff.size x → ¬ inSpan (mData + MktOff.activeLegs) 8 x → s'.mem x = s.mem x) := by
  have hMSz : MktOff.size.toNat = 400 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hActOff : MktOff.activeLegs.toNat = 288 := rfl
  have hSideOff : LegOff.side.toNat = 1 := rfl; have hRawOff : LegOff.rawBasis.toNat = 48 := rfl
  let lp := Program.legPtrAt fData slotIdx
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_u64_eq fData slotIdx hFNW hSlot
  have hActNW := u64_add_toNat_noWrap (a := mData) (b := MktOff.activeLegs) (by omega)
  have hSideNW := u64_add_toNat_noWrap (a := lp) (b := LegOff.side) (by omega)
  have hRawNW := u64_add_toNat_noWrap (a := lp) (b := LegOff.rawBasis) (by omega)
  let rRem := s.readU64 (lp + LegOff.rawBasis) - rawSub
  let s1 := s.writeU64 (lp + LegOff.rawBasis) rRem
  have hS1Act : s1.readU64 (mData + MktOff.activeLegs) = s.readU64 (mData + MktOff.activeLegs) :=
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      mem_writeU64_outside_span s _ x _ (by omega) fun hin => by
        have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF with hd | hd <;> omega
  have hFlatBlk : ∃ s2,
      (∀ {β : Type} (k : Unit → SolanaM β) (r : β) (sEnd : SvmState), k () s2 = .ok r sEnd →
        (if rRem == 0 then do storeU8 lp LegOff.side SIDE_FLAT; let __r ← Program.subU64At mData MktOff.activeLegs 1; k __r
         else k ()) s1 = .ok r sEnd) ∧
      s2.stackSp = s.stackSp ∧
      minAct - 1 ≤ (s2.readU64 (mData + MktOff.activeLegs)).toNat ∧
      (∀ x : UInt64, x ≠ lp + LegOff.side → ¬ inSpan (lp + LegOff.rawBasis) 8 x →
        ¬ inSpan (mData + MktOff.activeLegs) 8 x → s2.mem x = s.mem x) ∧
      s2.readU64 (lp + LegOff.rawBasis) = rRem := by
    by_cases h0 : (rRem == 0) = true
    · let u1 := s1.writeU8 (lp + LegOff.side) SIDE_FLAT
      let u2 := u1.writeU64 (mData + MktOff.activeLegs) (u1.readU64 (mData + MktOff.activeLegs) - 1)
      have hu1A : u1.readU64 (mData + MktOff.activeLegs) = s.readU64 (mData + MktOff.activeLegs) :=
        (readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU8_ne s1 _ x _ fun heq => by
          have := hx.1; have := hx.2; rw [heq] at *; rcases hDisjMF with hd | hd <;> omega).trans hS1Act
      refine ⟨u2, fun _ _ _ hk => by simp only [h0, ↓reduceIte]; exact step_st8 (step_ok ((prog_subU64At_ok_iff ..).mpr ⟨by rw [hu1A]; have : (1 : UInt64).toNat = 1 := rfl; omega, rfl⟩) hk),
        by dsimp only [u2, u1, s1]; rw [stackSp_writeU64, stackSp_writeU8, stackSp_writeU64],
        by rw [SvmState.readU64_writeU64_same, hu1A, u64_sub_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega,
        fun x hne hnr hna => (mem_writeU64_outside_span u1 _ x _ (by omega) hna).trans
          ((mem_writeU8_ne s1 _ x _ hne).trans (mem_writeU64_outside_span s _ x _ (by omega) hnr)),
        (readU64_eq_of_memEqRange (by omega) fun x hx =>
          (mem_writeU64_outside_span u1 _ x _ (by omega) fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF with hd | hd <;> omega).trans
            (mem_writeU8_ne s1 _ x _ fun heq => by have := hx.1; rw [heq] at *; omega)).trans
          (SvmState.readU64_writeU64_same s _ _)⟩
    · have h0F : (rRem == 0) = false := Bool.eq_false_iff.mpr h0
      exact ⟨s1, fun _ _ _ hk => by simp only [h0F, Bool.false_eq_true, ↓reduceIte]; exact hk,
        rfl, by rw [hS1Act]; omega,
        fun x _ hnr _ => mem_writeU64_outside_span s _ x _ (by omega) hnr,
        SvmState.readU64_writeU64_same s _ _⟩
  obtain ⟨s2, hFlatOk, hS2Sp, hS2Act, hS2Out, hS2Raw⟩ := hFlatBlk
  have hS2Mkt : ∀ o : UInt64, o.toNat + 8 ≤ 400 → (o.toNat + 8 ≤ 288 ∨ 296 ≤ o.toNat) →
      s2.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hS2Out x
      (fun heq => by have := hx.1; have := hx.2; rw [heq] at *; rcases hDisjMF with hd | hd <;> omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF with hd | hd <;> omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega)
  have hS2F : ∀ (b o : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fData.toNat + 976 →
      (b.toNat + o.toNat + 8 ≤ lp.toNat ∨ lp.toNat + 56 ≤ b.toNat + o.toNat) →
      s2.readU64 (b + o) = s.readU64 (b + o) := fun b o hlo hhi hsep => by
    have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hS2Out x
      (fun heq => by have := hx.1; have := hx.2; rw [heq] at *; omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF with hd | hd <;> omega)
  obtain ⟨hNot2, hMm2, hIm2, hBMm2, hBIm2, hLk2, hCap2⟩ :=
    hSyncB.of_eq (fun o ho hsep => hS2Mkt o ho (by omega))
      (fun o ho => hS2F fData o (Nat.le_refl _) (by omega) (Or.inl (by omega)))
      (fun o h1 h2 => hS2F lp o (by omega) (by omega) (Or.inr (by omega)))
  obtain ⟨s', hSyOk, hSpLo', hSpHi', hSyOut, _, _, _, _, _, _⟩ :=
    syncLegMargins_succeeds (mData := mData) (fData := fData) (slotIdx := slotIdx) (curSlot := curSlot) (rawMax := rawMax) (s := s2)
      (by rw [hS2Sp]; exact hSpLo) (by rw [hS2Sp]; exact hSpHi) hMHi hMNW hFHi hFNW hDisjMF hSlot
      (by rw [hS2Raw]; dsimp only [rRem]; rw [u64_sub_toNat_noWrap hSubLe]; omega)
      (by rw [hS2Mkt _ (by split <;> decide) (by split <;> decide)]; exact hAdlLe _)
      hNot2 hMm2 hIm2 hBMm2 hBIm2 hLk2 hCap2
  refine ⟨s', ?_, by rw [hS2Sp] at hSpLo'; exact hSpLo', by rw [hS2Sp] at hSpHi'; exact hSpHi', ?_, ?_⟩
  · unfold Program.debitLegRaw; exact step_ld64 (step_st64 (hFlatOk _ () s' hSyOk))
  · have hEqA : s'.readU64 (mData + MktOff.activeLegs) = s2.readU64 (mData + MktOff.activeLegs) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => hSyOut x (by have := hx.1; omega) fun hf => by
        have := hx.1; have := hx.2; have := hf.1; have := hf.2; rcases hDisjMF with hd | hd <;> omega
    rw [hEqA]; exact hS2Act
  · intro x hx hnf hna
    exact (hSyOut x hx hnf).trans (hS2Out x
      (fun heq => hnf ⟨by rw [heq]; omega, by rw [heq]; omega⟩)
      (fun hin => hnf ⟨by have := hin.1; omega, by have := hin.2; omega⟩) hna)

/-- Modular constructive spec for `Program.bilateralReduceCore` (`requirePosRemEff = false, clearDeficitIfFlat = true`):
    checks bilateral reduction bounds, derives new ADL factors, writes the 6 market OI/rawBasis/ADL fields,
    executes `debitLegRaw` on both legs, and conditionally clears `deficitMode`. -/
private theorem bilateralReduceCore_succeeds
    {mData fLData fSData slotL slotS q redL redS curSlot : UInt64} {s : SvmState}
    (hSpLo : 96 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFLHi : STACK_MEM_HI.toNat ≤ fLData.toNat) (hFLNW : fLData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hFSHi : STACK_MEM_HI.toNat ≤ fSData.toNat) (hFSNW : fSData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjML : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hDisjMS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hDisjLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSlotL : slotL.toNat < 8) (hSlotS : slotS.toNat < 8)
    (hQLeL : q.toNat ≤ (s.readU64 (mData + MktOff.oiLong)).toNat)
    (hQLeS : q.toNat ≤ (s.readU64 (mData + MktOff.oiShort)).toNat)
    (hRedLPos : 0 < redL.toNat) (hRedSPos : 0 < redS.toNat)
    (hRedLLeMkt : redL.toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat)
    (hRedSLeMkt : redS.toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hRedLLeLeg : redL.toNat ≤ (s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat)
    (hRedSLeLeg : redS.toNat ≤ (s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat)
    (hOiL'Le : (s.readU64 (mData + MktOff.oiLong)).toNat - q.toNat ≤
                 (s.readU64 (mData + MktOff.rawBasisLong)).toNat - redL.toNat)
    (hOiS'Le : (s.readU64 (mData + MktOff.oiShort)).toNat - q.toNat ≤
                 (s.readU64 (mData + MktOff.rawBasisShort)).toNat - redS.toNat)
    (hActGe2 : 2 ≤ (s.readU64 (mData + MktOff.activeLegs)).toNat)
    (hSyncL : LegSyncBounds mData fLData slotL (s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)) s)
    (hSyncS : LegSyncBounds mData fSData slotS (s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)) s) :
    ∃ sFin, Program.bilateralReduceCore mData fLData fSData slotL slotS q redL redS curSlot false true s = .ok () sFin ∧
      sFin.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) - q ∧
      sFin.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) - q ∧
      sFin.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) - redL ∧
      sFin.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) - redS := by
  have hMSz : MktOff.size.toNat = 400 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
  have hLpLN : lpL.toNat = fLData.toNat + 144 + slotL.toNat * 104 := legPtrAt_u64_eq fLData slotL hFLNW hSlotL
  have hLpSN : lpS.toNat = fSData.toNat + 144 + slotS.toNat * 104 := legPtrAt_u64_eq fSData slotS hFSNW hSlotS
  let oiL := s.readU64 (mData + MktOff.oiLong); let oiS := s.readU64 (mData + MktOff.oiShort)
  let rMktL := s.readU64 (mData + MktOff.rawBasisLong); let rMktS := s.readU64 (mData + MktOff.rawBasisShort)
  let oiL' := oiL - q; let oiS' := oiS - q; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
  obtain ⟨adlL', sAd1, hAd1Ok, hAdlL'Le, hSpA1Lo, hSpA1Hi, hA1Hi⟩ :=
    deriveAdlU64_succeeds oiL' rMktL' s (by omega) hSpHi
  obtain ⟨adlS', sAd2, hAd2Ok, hAdlS'Le, hSpA2Lo, hSpA2Hi, hA2Hi⟩ :=
    deriveAdlU64_succeeds oiS' rMktS' sAd1 (by omega) (by omega)
  let sM := (((((sAd2.writeU64 (mData + MktOff.oiLong) oiL').writeU64 (mData + MktOff.oiShort) oiS').writeU64
    (mData + MktOff.rawBasisLong) rMktL').writeU64 (mData + MktOff.rawBasisShort) rMktS').writeU64
    (mData + MktOff.adlLong) adlL').writeU64 (mData + MktOff.adlShort) adlS'
  have hMOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      (x.toNat < mData.toNat + 208 ∨ mData.toNat + 256 ≤ x.toNat) → sM.mem x = s.mem x := fun x hx hsep => by
    have hW : ∀ (st : SvmState) (o v : UInt64), 208 ≤ o.toNat → o.toNat + 8 ≤ 256 →
        (st.writeU64 (mData + o) v).mem x = st.mem x := fun st o v h1 h2 => by
      have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
      exact mem_writeU64_outside_span st _ x v (by omega) fun hin => by have := hin.1; have := hin.2; omega
    exact (hW _ MktOff.adlShort _ (by decide) (by decide)).trans
      ((hW _ MktOff.adlLong _ (by decide) (by decide)).trans
      ((hW _ MktOff.rawBasisShort _ (by decide) (by decide)).trans
      ((hW _ MktOff.rawBasisLong _ (by decide) (by decide)).trans
      ((hW _ MktOff.oiShort _ (by decide) (by decide)).trans
      ((hW sAd2 MktOff.oiLong _ (by decide) (by decide)).trans ((hA2Hi x hx).trans (hA1Hi x hx)))))))
  have hMMkt : ∀ o : UInt64, o.toNat + 8 ≤ 400 → (o.toNat + 8 ≤ 208 ∨ 256 ≤ o.toNat) →
      sM.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hMOut x (by have := hx.1; omega) (by have := hx.1; have := hx.2; omega)
  have hMFL : ∀ (b o : UInt64), fLData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fLData.toNat + 976 →
      sM.readU64 (b + o) = s.readU64 (b + o) := fun b o hlo hhi => by
    have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hMOut x (by have := hx.1; omega)
      (by have := hx.1; have := hx.2; rcases hDisjML with hd | hd <;> omega)
  have hMAdlLe : ∀ sideU : UInt8,
      (sM.readU64 (mData + if sideU == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat := by
    intro sideU; split
    · have : MktOff.adlLong.toNat = 240 := rfl; have : MktOff.adlShort.toNat = 248 := rfl
      have := u64_add_toNat_noWrap (a := mData) (b := MktOff.adlLong) (by omega)
      have := u64_add_toNat_noWrap (a := mData) (b := MktOff.adlShort) (by omega)
      have hEq : sM.readU64 (mData + MktOff.adlLong) = adlL' :=
        (readU64_eq_of_memEqRange (by omega) fun x hx =>
          mem_writeU64_outside_span _ _ x _ (by omega) fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega).trans
          (SvmState.readU64_writeU64_same _ _ _)
      rw [hEq]; exact hAdlL'Le
    · rw [show sM.readU64 (mData + MktOff.adlShort) = adlS' from SvmState.readU64_writeU64_same _ _ _]; exact hAdlS'Le
  obtain ⟨sD1, hD1Ok, hSpD1Lo, hSpD1Hi, hD1ActGe1, hD1Out⟩ :=
    debitLegRaw_succeeds (mData := mData) (fData := fLData) (slotIdx := slotL) (rawSub := redL) (curSlot := curSlot)
      (rawMax := s.readU64 (lpL + LegOff.rawBasis)) (minAct := 2) (s := sM)
      (by change 40 ≤ sAd2.stackSp.toNat; omega) (by change sAd2.stackSp.toNat ≤ _; omega)
      hMHi hMNW hFLHi hFLNW hDisjML hSlotL
      (by rw [hMFL lpL LegOff.rawBasis (by omega) (by have : LegOff.rawBasis.toNat = 48 := rfl; omega)]; exact hRedLLeLeg)
      (by rw [hMFL lpL LegOff.rawBasis (by omega) (by have : LegOff.rawBasis.toNat = 48 := rfl; omega)]; exact Nat.le_refl _)
      (by decide) (by rw [hMMkt MktOff.activeLegs (by decide) (by decide)]; exact hActGe2) hMAdlLe
      (hSyncL.of_eq (fun o ho hsep => hMMkt o ho (by omega))
        (fun o ho => hMFL fLData o (Nat.le_refl _) (by omega))
        (fun o _ h2 => hMFL lpL o (by omega) (by omega)))
  change sAd2.stackSp.toNat - 40 ≤ sD1.stackSp.toNat at hSpD1Lo
  change sD1.stackSp.toNat ≤ sAd2.stackSp.toNat at hSpD1Hi
  have hActOff : MktOff.activeLegs.toNat = 288 := rfl
  have hActNW := u64_add_toNat_noWrap (a := mData) (b := MktOff.activeLegs) (by omega)
  have hD1MktM : ∀ o : UInt64, o.toNat + 8 ≤ 400 → (o.toNat + 8 ≤ 288 ∨ 296 ≤ o.toNat) →
      sD1.readU64 (mData + o) = sM.readU64 (mData + o) := fun o ho hsep => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hD1Out x (by have := hx.1; omega)
      (fun hf => by have := hx.1; have := hx.2; have := hf.1; have := hf.2; rcases hDisjML with hd | hd <;> omega)
      (fun ha => by have := hx.1; have := hx.2; have := ha.1; have := ha.2; omega)
  have hD1FS : ∀ (b o : UInt64), fSData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fSData.toNat + 976 →
      sD1.readU64 (b + o) = s.readU64 (b + o) := fun b o hlo hhi => by
    have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      (hD1Out x (by have := hx.1; omega)
        (fun hf => by have := hx.1; have := hx.2; have := hf.1; have := hf.2; rcases hDisjLS with hd | hd <;> omega)
        (fun ha => by have := hx.1; have := hx.2; have := ha.1; have := ha.2; rcases hDisjMS with hd | hd <;> omega)).trans
        (hMOut x (by have := hx.1; omega) (by have := hx.1; have := hx.2; rcases hDisjMS with hd | hd <;> omega))
  obtain ⟨sD2, hD2Ok, _, _, _, hD2Out⟩ :=
    debitLegRaw_succeeds (mData := mData) (fData := fSData) (slotIdx := slotS) (rawSub := redS) (curSlot := curSlot)
      (rawMax := s.readU64 (lpS + LegOff.rawBasis)) (minAct := 1) (s := sD1)
      (by omega) (by omega) hMHi hMNW hFSHi hFSNW hDisjMS hSlotS
      (by rw [hD1FS lpS LegOff.rawBasis (by omega) (by have : LegOff.rawBasis.toNat = 48 := rfl; omega)]; exact hRedSLeLeg)
      (by rw [hD1FS lpS LegOff.rawBasis (by omega) (by have : LegOff.rawBasis.toNat = 48 := rfl; omega)]; exact Nat.le_refl _)
      (by decide) hD1ActGe1
      (fun sideU => by rw [hD1MktM _ (by split <;> decide) (by split <;> decide)]; exact hMAdlLe sideU)
      (hSyncS.of_eq (fun o ho hsep => (hD1MktM o ho (by omega)).trans (hMMkt o ho (by omega)))
        (fun o ho => hD1FS fSData o (Nat.le_refl _) (by omega))
        (fun o _ h2 => hD1FS lpS o (by omega) (by omega)))
  let sFin := if (rMktL' == 0 && rMktS' == 0 && sD2.readU64 (mData + MktOff.totalPosPnl) == 0)
              then sD2.writeU8 (mData + MktOff.deficitMode) 0 else sD2
  have hMFields : ∀ (o : UInt64), 208 ≤ o.toNat → o.toNat + 8 ≤ 240 →
      sFin.readU64 (mData + o) = sM.readU64 (mData + o) := fun o hlo hhi => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    have hD2M : sD2.readU64 (mData + o) = sM.readU64 (mData + o) :=
      (readU64_eq_of_memEqRange (by omega) fun x hx => hD2Out x (by have := hx.1; omega)
        (fun hf => by have := hx.1; have := hx.2; have := hf.1; have := hf.2; rcases hDisjMS with hd | hd <;> omega)
        (fun ha => by have := hx.1; have := hx.2; have := ha.1; have := ha.2; omega)).trans
        (hD1MktM o (by omega) (by omega))
    dsimp only [sFin]; split
    · have : MktOff.deficitMode.toNat = 5 := rfl
      have := u64_add_toNat_noWrap (a := mData) (b := MktOff.deficitMode) (by omega)
      exact (readU64_eq_of_memEqRange (by omega) fun x hx =>
        mem_writeU8_ne sD2 _ x 0 fun heq => by have := hx.1; rw [heq] at *; omega).trans hD2M
    · exact hD2M
  have hSM64 : ∀ (o1 o2 : UInt64) (v1 v2 : UInt64), 208 ≤ o1.toNat → o1.toNat + 8 ≤ 256 →
      208 ≤ o2.toNat → o2.toNat + 8 ≤ 256 → (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      ∀ (st : SvmState), (st.writeU64 (mData + o1) v1).readU64 (mData + o2) = st.readU64 (mData + o2) := fun o1 o2 v1 _ h1a h1b h2a h2b hd st => by
    have := u64_add_toNat_noWrap (a := mData) (b := o1) (by omega)
    have := u64_add_toNat_noWrap (a := mData) (b := o2) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      mem_writeU64_outside_span st _ x v1 (by omega) fun hin => by
        have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hd with h | h <;> omega
  have hSFOiL : sFin.readU64 (mData + MktOff.oiLong) = oiL' := by
    rw [hMFields MktOff.oiLong (by decide) (by decide)]
    dsimp only [sM]
    rw [hSM64 MktOff.adlShort MktOff.oiLong _ oiL' (by decide) (by decide) (by decide) (by decide) (by decide),
        hSM64 MktOff.adlLong MktOff.oiLong _ oiL' (by decide) (by decide) (by decide) (by decide) (by decide),
        hSM64 MktOff.rawBasisShort MktOff.oiLong _ oiL' (by decide) (by decide) (by decide) (by decide) (by decide),
        hSM64 MktOff.rawBasisLong MktOff.oiLong _ oiL' (by decide) (by decide) (by decide) (by decide) (by decide),
        hSM64 MktOff.oiShort MktOff.oiLong _ oiL' (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hSFOiS : sFin.readU64 (mData + MktOff.oiShort) = oiS' := by
    rw [hMFields MktOff.oiShort (by decide) (by decide)]
    dsimp only [sM]
    rw [hSM64 MktOff.adlShort MktOff.oiShort _ oiS' (by decide) (by decide) (by decide) (by decide) (by decide),
        hSM64 MktOff.adlLong MktOff.oiShort _ oiS' (by decide) (by decide) (by decide) (by decide) (by decide),
        hSM64 MktOff.rawBasisShort MktOff.oiShort _ oiS' (by decide) (by decide) (by decide) (by decide) (by decide),
        hSM64 MktOff.rawBasisLong MktOff.oiShort _ oiS' (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hSFRML : sFin.readU64 (mData + MktOff.rawBasisLong) = rMktL' := by
    rw [hMFields MktOff.rawBasisLong (by decide) (by decide)]
    dsimp only [sM]
    rw [hSM64 MktOff.adlShort MktOff.rawBasisLong _ rMktL' (by decide) (by decide) (by decide) (by decide) (by decide),
        hSM64 MktOff.adlLong MktOff.rawBasisLong _ rMktL' (by decide) (by decide) (by decide) (by decide) (by decide),
        hSM64 MktOff.rawBasisShort MktOff.rawBasisLong _ rMktL' (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hSFRMS : sFin.readU64 (mData + MktOff.rawBasisShort) = rMktS' := by
    rw [hMFields MktOff.rawBasisShort (by decide) (by decide)]
    dsimp only [sM]
    rw [hSM64 MktOff.adlShort MktOff.rawBasisShort _ rMktS' (by decide) (by decide) (by decide) (by decide) (by decide),
        hSM64 MktOff.adlLong MktOff.rawBasisShort _ rMktS' (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have h0N : (0 : UInt64).toNat = 0 := rfl
  refine ⟨sFin, ?_, hSFOiL, hSFOiS, hSFRML, hSFRMS⟩
  unfold Program.bilateralReduceCore
  refine step_ld64 (step_ld64 (step_ld64 (step_ld64 (step_req ?_ (step_ld64 (step_ld64 (step_req ?_ (step_req ?_
    (step_ok hAd1Ok (step_ok hAd2Ok ?_))))))))))
  · have hRedLPos' : redL > 0 := UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact hRedLPos)
    have hRedSPos' : redS > 0 := UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact hRedSPos)
    simp only [decide_eq_true (UInt64.le_iff_toNat_le.mpr hQLeL), decide_eq_true (UInt64.le_iff_toNat_le.mpr hQLeS),
      decide_eq_true hRedLPos', decide_eq_true hRedSPos',
      decide_eq_true (UInt64.le_iff_toNat_le.mpr hRedLLeMkt), decide_eq_true (UInt64.le_iff_toNat_le.mpr hRedSLeMkt)]; rfl
  · simp only [decide_eq_true (UInt64.le_iff_toNat_le.mpr hRedLLeLeg), decide_eq_true (UInt64.le_iff_toNat_le.mpr hRedSLeLeg)]; rfl
  · change (decide (oiL' ≤ rMktL') && decide (oiS' ≤ rMktS')) = true
    have h1 : oiL' ≤ rMktL' := UInt64.le_iff_toNat_le.mpr (by dsimp only [oiL', rMktL']; rw [u64_sub_toNat_noWrap hQLeL, u64_sub_toNat_noWrap hRedLLeMkt]; exact hOiL'Le)
    have h2 : oiS' ≤ rMktS' := UInt64.le_iff_toNat_le.mpr (by dsimp only [oiS', rMktS']; rw [u64_sub_toNat_noWrap hQLeS, u64_sub_toNat_noWrap hRedSLeMkt]; exact hOiS'Le)
    simp only [decide_eq_true h1, decide_eq_true h2]; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine step_st64 (step_st64 (step_st64 (step_st64 (step_st64 (step_st64 (step_ok hD1Ok (step_ok hD2Ok (step_ld64 ?_))))))))
    change (if (rMktL' == 0 && rMktS' == 0 && sD2.readU64 (mData + MktOff.totalPosPnl) == 0) = true
            then storeU8 mData MktOff.deficitMode 0 else pure ()) sD2 = .ok () sFin
    by_cases hD : (rMktL' == 0 && rMktS' == 0 && sD2.readU64 (mData + MktOff.totalPosPnl) == 0) = true
    · simp only [hD, ↓reduceIte]; exact (storeU8_ok_iff ..).mpr (by dsimp only [sFin]; simp only [hD, ↓reduceIte])
    · have hDF : (rMktL' == 0 && rMktS' == 0 && sD2.readU64 (mData + MktOff.totalPosPnl) == 0) = false := Bool.eq_false_iff.mpr hD
      simp only [hDF, Bool.false_eq_true, ↓reduceIte]; dsimp only [sFin]; simp only [hDF, Bool.false_eq_true, ↓reduceIte]; rfl

/-- Private tail helper for `op15_forceClosePair_succeeds`: starting from free state `sS1`
    (after both `settleAndRefreshLeg` calls), executes the entire remainder of `handleForceClosePair`
    (S10 `capL`/`capS` computation, `sideCapAndRedU64` × 2, `bilateralReduceCore`, `freeLegIfEmpty` × 2, and `log64`). -/
private theorem op15_oiUpdateAndClose_succeeds
    {mData fLData fSData slotL slotS curSlot mid0 rawL0 rawS0 : UInt64}
    {sS1 : SvmState}
    (hSpLo : 144 ≤ sS1.stackSp.toNat) (hSpHi : sS1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFLHi : STACK_MEM_HI.toNat ≤ fLData.toNat) (hFLNW : fLData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hFSHi : STACK_MEM_HI.toNat ≤ fSData.toNat) (hFSNW : fSData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjML : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hDisjMS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hDisjLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSlotL : slotL.toNat < 8) (hSlotS : slotS.toNat < 8)
    (_hSideL : sS1.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG)
    (_hSideS : sS1.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT)
    (hRawL : sS1.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) = rawL0)
    (hRawS : sS1.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) = rawS0)
    (hRawLPos : 0 < rawL0.toNat) (hRawSPos : 0 < rawS0.toNat)
    (hOiLPos : 0 < (sS1.readU64 (mData + MktOff.oiLong)).toNat)
    (hOiSPos : 0 < (sS1.readU64 (mData + MktOff.oiShort)).toNat)
    (hOiLLeR : (sS1.readU64 (mData + MktOff.oiLong)).toNat ≤ (sS1.readU64 (mData + MktOff.rawBasisLong)).toNat)
    (hOiSLeR : (sS1.readU64 (mData + MktOff.oiShort)).toNat ≤ (sS1.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hLegLLeM : rawL0.toNat ≤ (sS1.readU64 (mData + MktOff.rawBasisLong)).toNat)
    (hLegSLeM : rawS0.toNat ≤ (sS1.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (_hAdlLLe : (sS1.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (_hAdlSLe : (sS1.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hActGe2 : 2 ≤ (sS1.readU64 (mData + MktOff.activeLegs)).toNat)
    (hSyncL : LegSyncBounds mData fLData slotL rawL0 sS1)
    (hSyncS : LegSyncBounds mData fSData slotS rawS0 sS1)
    (hCapLPos : 0 < mulDivNat rawL0.toNat (sS1.readU64 (mData + MktOff.oiLong)).toNat
                      (sS1.readU64 (mData + MktOff.rawBasisLong)).toNat)
    (hCapSPos : 0 < mulDivNat rawS0.toNat (sS1.readU64 (mData + MktOff.oiShort)).toNat
                      (sS1.readU64 (mData + MktOff.rawBasisShort)).toNat) :
    let oiL0 := sS1.readU64 (mData + MktOff.oiLong)
    let oiS0 := sS1.readU64 (mData + MktOff.oiShort)
    let rMktL0 := sS1.readU64 (mData + MktOff.rawBasisLong)
    let rMktS0 := sS1.readU64 (mData + MktOff.rawBasisShort)
    ∃ sFin q redL redS,
      (do
        let rLegL ← loadU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis
        let rLegS ← loadU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis
        let oiL ← loadU64 mData MktOff.oiLong
        let oiS ← loadU64 mData MktOff.oiShort
        let rMktL ← loadU64 mData MktOff.rawBasisLong
        let rMktS ← loadU64 mData MktOff.rawBasisShort
        SolanaM.require (rLegL > 0 && rLegS > 0 && rMktL > 0 && rMktS > 0 && oiL > 0 && oiS > 0) PErr.nonzeroOi
        let capL ←
          if oiL == rMktL then pure (if rLegL < oiL then rLegL else oiL)
          else do let c ← Math.mulDiv64 rLegL oiL rMktL; pure (if c < oiL then c else oiL)
        let capS ←
          if oiS == rMktS then pure (if rLegS < oiS then rLegS else oiS)
          else do let c ← Math.mulDiv64 rLegS oiS rMktS; pure (if c < oiS then c else oiS)
        let q := if capL < capS then capL else capS
        SolanaM.require (q > 0) PErr.invalidParams
        let redL ← Program.sideCapAndRedU64 oiL rMktL rLegL q
        let redS ← Program.sideCapAndRedU64 oiS rMktS rLegS q
        Program.bilateralReduceCore mData fLData fSData slotL slotS q redL redS curSlot false true
        Program.freeLegIfEmpty fLData slotL
        Program.freeLegIfEmpty fSData slotS
        LeanSVM.log64 EvtTag.forceClose mid0 q (oiL - q) curSlot) sS1 = .ok () sFin ∧
      0 < q.toNat ∧ q.toNat ≤ oiL0.toNat ∧ q.toNat ≤ oiS0.toNat ∧
      0 < redL.toNat ∧ redL.toNat ≤ rMktL0.toNat ∧
      0 < redS.toNat ∧ redS.toNat ≤ rMktS0.toNat ∧
      sFin.readU64 (mData + MktOff.oiLong) = oiL0 - q ∧
      sFin.readU64 (mData + MktOff.oiShort) = oiS0 - q ∧
      sFin.readU64 (mData + MktOff.rawBasisLong) = rMktL0 - redL ∧
      sFin.readU64 (mData + MktOff.rawBasisShort) = rMktS0 - redS ∧
      (sFin.readU64 (mData + MktOff.oiLong)).toNat ≤ (sFin.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
      (sFin.readU64 (mData + MktOff.oiShort)).toNat ≤ (sFin.readU64 (mData + MktOff.rawBasisShort)).toNat := by
  intro oiL0 oiS0 rMktL0 rMktS0
  have hMSz : MktOff.size.toNat = 400 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
  have hLpLN : lpL.toNat = fLData.toNat + 144 + slotL.toNat * 104 := legPtrAt_u64_eq fLData slotL hFLNW hSlotL
  have hLpSN : lpS.toNat = fSData.toNat + 144 + slotS.toNat * 104 := legPtrAt_u64_eq fSData slotS hFSNW hSlotS
  have hAfterCaps : ∀ (capL capS : UInt64) (sC2 : SvmState),
      128 ≤ sC2.stackSp.toNat → sC2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sC2.mem x = sS1.mem x) →
      capL.toNat = (if oiL0 == rMktL0 then min rawL0.toNat oiL0.toNat
                    else min (mulDivNat rawL0.toNat oiL0.toNat rMktL0.toNat) oiL0.toNat) →
      capS.toNat = (if oiS0 == rMktS0 then min rawS0.toNat oiS0.toNat
                    else min (mulDivNat rawS0.toNat oiS0.toNat rMktS0.toNat) oiS0.toNat) →
      0 < capL.toNat → capL.toNat ≤ oiL0.toNat →
      0 < capS.toNat → capS.toNat ≤ oiS0.toNat →
      ∃ sFin redL redS,
        (let q := if capL < capS then capL else capS
         do
          SolanaM.require (q > 0) PErr.invalidParams
          let redL ← Program.sideCapAndRedU64 oiL0 rMktL0 rawL0 q
          let redS ← Program.sideCapAndRedU64 oiS0 rMktS0 rawS0 q
          Program.bilateralReduceCore mData fLData fSData slotL slotS q redL redS curSlot false true
          Program.freeLegIfEmpty fLData slotL
          Program.freeLegIfEmpty fSData slotS
          LeanSVM.log64 EvtTag.forceClose mid0 q (oiL0 - q) curSlot) sC2 = .ok () sFin ∧
        let q := if capL < capS then capL else capS
        0 < q.toNat ∧ q.toNat ≤ oiL0.toNat ∧ q.toNat ≤ oiS0.toNat ∧
        0 < redL.toNat ∧ redL.toNat ≤ rMktL0.toNat ∧
        0 < redS.toNat ∧ redS.toNat ≤ rMktS0.toNat ∧
        sFin.readU64 (mData + MktOff.oiLong) = oiL0 - q ∧
        sFin.readU64 (mData + MktOff.oiShort) = oiS0 - q ∧
        sFin.readU64 (mData + MktOff.rawBasisLong) = rMktL0 - redL ∧
        sFin.readU64 (mData + MktOff.rawBasisShort) = rMktS0 - redS ∧
        (sFin.readU64 (mData + MktOff.oiLong)).toNat ≤ (sFin.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
        (sFin.readU64 (mData + MktOff.oiShort)).toNat ≤ (sFin.readU64 (mData + MktOff.rawBasisShort)).toNat := by
    intro capL capS sC2 hSpC2Lo hSpC2Hi hC2Eq hC1Val hC2Val hC1Pos hC1LeOi hC2Pos hC2LeOi
    let q := if capL < capS then capL else capS
    have hQPos : 0 < q.toNat := by dsimp only [q]; split <;> omega
    have hQLeCapL : q.toNat ≤ capL.toNat := by
      dsimp only [q]; by_cases hLt : capL < capS
      · simp only [hLt, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hLt, ↓reduceIte]
        exact Nat.le_of_not_lt fun h => hLt (UInt64.lt_iff_toNat_lt.mpr h)
    have hQLeCapS : q.toNat ≤ capS.toNat := by
      dsimp only [q]; by_cases hLt : capL < capS
      · simp only [hLt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hLt)
      · simp only [hLt, ↓reduceIte]; exact Nat.le_refl _
    have hQLeL : q.toNat ≤ oiL0.toNat := Nat.le_trans hQLeCapL hC1LeOi
    have hQLeS : q.toNat ≤ oiS0.toNat := Nat.le_trans hQLeCapS hC2LeOi
    obtain ⟨redL, sPr1, hPr1Ok, hRedLPos, hRedLLeLeg, hRedLLeMkt, hOiL'Le, hSpP1Lo, hSpP1Hi, hP1Hi⟩ :=
      sideCapAndRedU64_succeeds oiL0 rMktL0 rawL0 q sC2 (by omega) (by omega) hQPos hQLeL hOiLLeR hRawLPos hLegLLeM (by rw [← hC1Val]; exact hQLeCapL)
    obtain ⟨redS, sPr2, hPr2Ok, hRedSPos, hRedSLeLeg, hRedSLeMkt, hOiS'Le, hSpP2Lo, hSpP2Hi, hP2Hi⟩ :=
      sideCapAndRedU64_succeeds oiS0 rMktS0 rawS0 q sPr1 (by omega) (by omega) hQPos hQLeS hOiSLeR hRawSPos hLegSLeM (by rw [← hC2Val]; exact hQLeCapS)
    have hPr2EqS1 : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sPr2.mem x = sS1.mem x :=
      fun x hx => (hP2Hi x hx).trans ((hP1Hi x hx).trans (hC2Eq x hx))
    have hPr2Mkt : ∀ o : UInt64, o.toNat + 8 ≤ 400 → sPr2.readU64 (mData + o) = sS1.readU64 (mData + o) := fun o ho =>
      readU64_of_eqHi hPr2EqS1 (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    have hPr2Rd : ∀ (b o : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
        sPr2.readU64 (b + o) = sS1.readU64 (b + o) := fun b o hb hnw =>
      readU64_of_eqHi hPr2EqS1 (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    have hPr2RawL : sPr2.readU64 (lpL + LegOff.rawBasis) = rawL0 :=
      (hPr2Rd lpL LegOff.rawBasis (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega)).trans hRawL
    have hPr2RawS : sPr2.readU64 (lpS + LegOff.rawBasis) = rawS0 :=
      (hPr2Rd lpS LegOff.rawBasis (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega)).trans hRawS
    obtain ⟨sBrc, hBrcOk, hBrcOiL, hBrcOiS, hBrcRML, hBrcRMS⟩ := bilateralReduceCore_succeeds
      (mData := mData) (fLData := fLData) (fSData := fSData) (slotL := slotL) (slotS := slotS)
      (q := q) (redL := redL) (redS := redS) (curSlot := curSlot) (s := sPr2)
      (by omega) (by omega) hMHi hMNW hFLHi hFLNW hFSHi hFSNW hDisjML hDisjMS hDisjLS hSlotL hSlotS
      (by rw [hPr2Mkt MktOff.oiLong (by decide)]; exact hQLeL)
      (by rw [hPr2Mkt MktOff.oiShort (by decide)]; exact hQLeS)
      hRedLPos hRedSPos
      (by rw [hPr2Mkt MktOff.rawBasisLong (by decide)]; exact hRedLLeMkt)
      (by rw [hPr2Mkt MktOff.rawBasisShort (by decide)]; exact hRedSLeMkt)
      (by rw [hPr2RawL]; exact hRedLLeLeg)
      (by rw [hPr2RawS]; exact hRedSLeLeg)
      (by rw [hPr2Mkt MktOff.oiLong (by decide), hPr2Mkt MktOff.rawBasisLong (by decide)]; exact hOiL'Le)
      (by rw [hPr2Mkt MktOff.oiShort (by decide), hPr2Mkt MktOff.rawBasisShort (by decide)]; exact hOiS'Le)
      (by rw [hPr2Mkt MktOff.activeLegs (by decide)]; exact hActGe2)
      (by rw [hPr2RawL]; exact hSyncL.of_eq (fun o ho _ => hPr2Mkt o ho)
            (fun o ho => hPr2Rd fLData o hFLHi (by omega)) (fun o _ h2 => hPr2Rd lpL o (by omega) (by omega)))
      (by rw [hPr2RawS]; exact hSyncS.of_eq (fun o ho _ => hPr2Mkt o ho)
            (fun o ho => hPr2Rd fSData o hFSHi (by omega)) (fun o _ h2 => hPr2Rd lpS o (by omega) (by omega)))
    obtain ⟨sFr1, hFr1Ok, _, hFr1Out⟩ := freeLegIfEmpty_total (fData := fLData) (slotIdx := slotL) (s := sBrc) hFLNW hSlotL
    obtain ⟨sFr2, hFr2Ok, _, hFr2Out⟩ := freeLegIfEmpty_total (fData := fSData) (slotIdx := slotS) (s := sFr1) hFSNW hSlotS
    let sFin : SvmState := { sFr2 with logs := sFr2.logs ++ [s!"{EvtTag.forceClose} {mid0} {q} {oiL0 - q} {curSlot}"] }
    have hFinMkt : ∀ o : UInt64, o.toNat + 8 ≤ 400 → sFin.readU64 (mData + o) = sBrc.readU64 (mData + o) := fun o ho => by
      have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx =>
        (hFr2Out x fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMS with hd | hd <;> omega).trans
        (hFr1Out x fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjML with hd | hd <;> omega)
    have hFinOiL : sFin.readU64 (mData + MktOff.oiLong) = oiL0 - q :=
      (hFinMkt MktOff.oiLong (by decide)).trans (hBrcOiL.trans (by rw [hPr2Mkt MktOff.oiLong (by decide)]))
    have hFinOiS : sFin.readU64 (mData + MktOff.oiShort) = oiS0 - q :=
      (hFinMkt MktOff.oiShort (by decide)).trans (hBrcOiS.trans (by rw [hPr2Mkt MktOff.oiShort (by decide)]))
    have hFinRML : sFin.readU64 (mData + MktOff.rawBasisLong) = rMktL0 - redL :=
      (hFinMkt MktOff.rawBasisLong (by decide)).trans (hBrcRML.trans (by rw [hPr2Mkt MktOff.rawBasisLong (by decide)]))
    have hFinRMS : sFin.readU64 (mData + MktOff.rawBasisShort) = rMktS0 - redS :=
      (hFinMkt MktOff.rawBasisShort (by decide)).trans (hBrcRMS.trans (by rw [hPr2Mkt MktOff.rawBasisShort (by decide)]))
    have h0N : (0 : UInt64).toNat = 0 := rfl
    refine ⟨sFin, redL, redS, ?_, hQPos, hQLeL, hQLeS, hRedLPos, hRedLLeMkt, hRedSPos, hRedSLeMkt,
      hFinOiL, hFinOiS, hFinRML, hFinRMS, ?_, ?_⟩
    · exact step_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact hQPos)))
        (step_ok hPr1Ok (step_ok hPr2Ok (step_ok hBrcOk (step_ok hFr1Ok (step_ok hFr2Ok rfl)))))
    · rw [hFinOiL, hFinRML, u64_sub_toNat_noWrap hQLeL, u64_sub_toNat_noWrap hRedLLeMkt]; exact hOiL'Le
    · rw [hFinOiS, hFinRMS, u64_sub_toNat_noWrap hQLeS, u64_sub_toNat_noWrap hRedSLeMkt]; exact hOiS'Le
  have hCapBranch : ∀ (rLeg oi rMkt : UInt64) (st : SvmState),
      8 ≤ st.stackSp.toNat → st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      0 < rLeg.toNat → 0 < oi.toNat → oi.toNat ≤ rMkt.toNat →
      0 < mulDivNat rLeg.toNat oi.toNat rMkt.toNat →
      ∃ cap st',
        (∀ {β : Type} (cont : UInt64 → SolanaM β) (r : β) (sEnd : SvmState),
          cont cap st' = .ok r sEnd →
          (if oi == rMkt then do let c ← pure (if rLeg < oi then rLeg else oi); cont c
           else do let x ← Math.mulDiv64 rLeg oi rMkt; let c ← pure (if x < oi then x else oi); cont c) st = .ok r sEnd) ∧
        cap.toNat = (if oi == rMkt then min rLeg.toNat oi.toNat
                     else min (mulDivNat rLeg.toNat oi.toNat rMkt.toNat) oi.toNat) ∧
        0 < cap.toNat ∧ cap.toNat ≤ oi.toNat ∧
        st.stackSp.toNat - 8 ≤ st'.stackSp.toNat ∧ st'.stackSp.toNat ≤ st.stackSp.toNat ∧
        (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → st'.mem x = st.mem x) := by
    intro rLeg oi rMkt st hSLo _ hRLPos hOiPos hOiLe hCapPos
    have hRMktPos : 0 < rMkt.toNat := by omega
    have hRMktNe : rMkt ≠ 0 := fun h => by rw [h] at hRMktPos; exact Nat.lt_irrefl 0 hRMktPos
    by_cases hEq : (oi == rMkt) = true
    · refine ⟨if rLeg < oi then rLeg else oi, st, fun _ _ _ hc => by simp only [hEq, ↓reduceIte]; exact step_ok rfl hc,
        ?_, ?_, ?_, by omega, Nat.le_refl _, fun _ _ => rfl⟩
      · simp only [hEq, ↓reduceIte]; split
        · have := UInt64.lt_iff_toNat_lt.mp ‹_›; omega
        · have : ¬ rLeg.toNat < oi.toNat := fun h => ‹¬ _› (UInt64.lt_iff_toNat_lt.mpr h); omega
      · split <;> omega
      · split
        · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
        · exact Nat.le_refl _
    · have hEqF : (oi == rMkt) = false := Bool.eq_false_iff.mpr hEq
      have hLe : rLeg.toNat * oi.toNat / rMkt.toNat ≤ rLeg.toNat :=
        MathSpecs.floorMulDiv_le_left rLeg.toNat oi.toNat rMkt.toNat hOiLe
      have hNoOv : rLeg.toNat * oi.toNat / rMkt.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hLe rLeg.toNat_lt
      obtain ⟨c, st', hMd, hCNat, hSp', hMem'⟩ := Math.mulDiv64_succeeds rLeg oi rMkt st hRMktNe hNoOv hSLo
      have hSpB : st.stackSp.toNat - 8 ≤ st'.stackSp.toNat ∧ st'.stackSp.toNat ≤ st.stackSp.toNat := by
        rcases hSp' with he | he
        · rw [he]; omega
        · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
      have hCapV : (if c < oi then c else oi).toNat = min (mulDivNat rLeg.toNat oi.toNat rMkt.toNat) oi.toNat := by
        change (if c < oi then c else oi).toNat = min (rLeg.toNat * oi.toNat / rMkt.toNat) oi.toNat
        split
        · have := UInt64.lt_iff_toNat_lt.mp ‹_›; rw [← hCNat]; omega
        · have : ¬ c.toNat < oi.toNat := fun h => ‹¬ _› (UInt64.lt_iff_toNat_lt.mpr h); rw [← hCNat]; omega
      have hCPos : 0 < c.toNat := by rw [hCNat]; exact hCapPos
      refine ⟨if c < oi then c else oi, st',
        fun _ _ _ hc => by simp only [hEqF, Bool.false_eq_true, ↓reduceIte]; exact step_ok hMd (step_ok rfl hc),
        by simp only [hEqF, Bool.false_eq_true, ↓reduceIte]; exact hCapV, ?_, ?_, hSpB.1, hSpB.2,
        fun x hx => hMem' x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩
      · split <;> omega
      · split
        · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
        · exact Nat.le_refl _
  obtain ⟨capL, sC1, hC1Step, hC1Val, hC1Pos, hC1LeOi, hSpC1Lo, hSpC1Hi, hC1Hi⟩ :=
    hCapBranch rawL0 oiL0 rMktL0 sS1 (by omega) hSpHi hRawLPos hOiLPos hOiLLeR hCapLPos
  obtain ⟨capS, sC2, hC2Step, hC2Val, hC2Pos, hC2LeOi, hSpC2Lo, hSpC2Hi, hC2Hi⟩ :=
    hCapBranch rawS0 oiS0 rMktS0 sC1 (by omega) (by omega) hRawSPos hOiSPos hOiSLeR hCapSPos
  obtain ⟨sFin, redL, redS, hAfterOk, hQPos, hQLeL, hQLeS, hRedLPos, hRedLLeMkt, hRedSPos, hRedSLeMkt,
    hFinOiL, hFinOiS, hFinRML, hFinRMS, hOiL'Le, hOiS'Le⟩ :=
    hAfterCaps capL capS sC2 (by omega) (by omega) (fun x hx => (hC2Hi x (by omega)).trans (hC1Hi x hx))
      hC1Val hC2Val hC1Pos hC1LeOi hC2Pos hC2LeOi
  refine ⟨sFin, if capL < capS then capL else capS, redL, redS, ?_, hQPos, hQLeL, hQLeS,
    hRedLPos, hRedLLeMkt, hRedSPos, hRedSLeMkt, hFinOiL, hFinOiS, hFinRML, hFinRMS, hOiL'Le, hOiS'Le⟩
  refine step_ld64 (step_ld64 (step_ld64 (step_ld64 (step_ld64 (step_ld64 ?_)))))
  rw [hRawL, hRawS]
  have h0N : (0 : UInt64).toNat = 0 := rfl
  have hRMktLPos : 0 < rMktL0.toNat := by omega
  have hRMktSPos : 0 < rMktS0.toNat := by omega
  have hNZReq : (decide (rawL0 > 0) && decide (rawS0 > 0) && decide (rMktL0 > 0) &&
                 decide (rMktS0 > 0) && decide (oiL0 > 0) && decide (oiS0 > 0)) = true := by
    have h1 : decide (rawL0 > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact hRawLPos))
    have h2 : decide (rawS0 > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact hRawSPos))
    have h3 : decide (rMktL0 > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact hRMktLPos))
    have h4 : decide (rMktS0 > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact hRMktSPos))
    have h5 : decide (oiL0 > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact hOiLPos))
    have h6 : decide (oiS0 > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact hOiSPos))
    simp only [h1, h2, h3, h4, h5, h6]; rfl
  exact step_req hNZReq (hC1Step _ () sFin (hC2Step _ () sFin hAfterOk))

/-- Private frame helper for `settleAndRefreshLeg_windDown_succeeds`: derives preservation on a
    disjoint portfolio `fOther`, on all market fields outside `[176, 200)`, and on `MktOff.status`
    without carrying 80+ theorem hypotheses into `omega`. -/
private theorem settle_frame_helpers
    {dData mData fThis fOther : UInt64} {s0 s1 : SvmState}
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64)
    (hMHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFOHi : STACK_MEM_HI.toNat ≤ fOther.toNat)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDO : spansDisjoint dData DexOff.size fOther PflOff.size)
    (hDisjMO : spansDisjoint mData MktOff.size fOther PflOff.size)
    (hDisjMT : spansDisjoint mData MktOff.size fThis PflOff.size)
    (hDisjTO : spansDisjoint fThis PflOff.size fOther PflOff.size)
    (hOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (mData + MktOff.realizedPool) 8 x → ¬ inSpan (mData + MktOff.totalPosPnl) 8 x →
      ¬ inSpan (dData + DexOff.totalResidual) 8 x → ¬ inSpan (dData + DexOff.totalCapital) 8 x →
      ¬ inSpan fThis PflOff.size x → s1.mem x = s0.mem x) :
    (∀ x : UInt64, inSpan fOther PflOff.size x → s1.mem x = s0.mem x) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ 400 → (o.toNat + 8 ≤ 176 ∨ (184 ≤ o.toNat ∧ o.toNat + 8 ≤ 192) ∨ 200 ≤ o.toNat) →
      s1.readU64 (mData + o) = s0.readU64 (mData + o)) ∧
    s1.readU8 (mData + MktOff.status) = s0.readU8 (mData + MktOff.status) := by
  have hDSz : DexOff.size.toNat = 128 := rfl; have hMSz : MktOff.size.toNat = 400 := rfl
  have hFSz : PflOff.size.toNat = 976 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have : MktOff.realizedPool.toNat = 176 := rfl; have : MktOff.totalPosPnl.toNat = 192 := rfl
  have : DexOff.totalResidual.toNat = 112 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl
  have : MktOff.status.toNat = 4 := rfl
  have := u64_add_toNat_noWrap (a := mData) (b := MktOff.realizedPool) (by omega)
  have := u64_add_toNat_noWrap (a := mData) (b := MktOff.totalPosPnl) (by omega)
  have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalResidual) (by omega)
  have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalCapital) (by omega)
  have := u64_add_toNat_noWrap (a := mData) (b := MktOff.status) (by omega)
  refine ⟨fun x hx => ?_, fun o ho hsep => ?_, ?_⟩
  · have := hx.1; have := hx.2
    exact hOut x (by omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjMO with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjMO with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjDO with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjDO with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjTO with hd | hd <;> omega)
  · have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hOut x (by have := hx.1; omega)
      (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
      (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
      (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjDM with hd | hd <;> omega)
      (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjDM with hd | hd <;> omega)
      (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjMT with hd | hd <;> omega)
  · exact hOut (mData + MktOff.status) (by omega)
      (fun h => by have := h.1; have := h.2; omega)
      (fun h => by have := h.1; have := h.2; omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjDM with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjDM with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjMT with hd | hd <;> omega)

private theorem op15_handleForceClosePair_exec
    {input : Ptr} {s sClk sL1 sS1 sFin : SvmState}
    {dex mkt pflL pflS : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {slotL slotS wL wS : UInt64}
    (hParse   : parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s)
    (hDexWr   : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0)
    (hMktWr   : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hFLWr    : s.readU8 (pflL + ABI.accIsWritableOffset) ≠ 0)
    (hFSWr    : s.readU8 (pflS + ABI.accIsWritableOffset) ≠ 0)
    (hPflNe   : accKey s pflL ≠ accKey s pflS)
    (hDexOwn  : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMag  : s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX)
    (hMktOwn  : accOwner s mkt = readPubkey s progId) (hMktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMktMag  : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hFLOwn   : accOwner s pflL = readPubkey s progId) (hFLLen : s.readU64 (pflL + ABI.accDataLenOffset) = PflOff.size)
    (hFLMag   : s.readU32 (AccountView.dataPtr pflL + 0) = MAGIC_PORTFOLIO)
    (hFSOwn   : accOwner s pflS = readPubkey s progId) (hFSLen : s.readU64 (pflS + ABI.accDataLenOffset) = PflOff.size)
    (hFSMag   : s.readU32 (AccountView.dataPtr pflS + 0) = MAGIC_PORTFOLIO)
    (hMktDex  : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex))
    (hFLDex   : accKey s dex = readPubkey s (AccountView.dataPtr pflL + PflOff.dex))
    (hFSDex   : accKey s dex = readPubkey s (AccountView.dataPtr pflS + PflOff.dex))
    (hWD      : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN)
    (hUnlOv   : (s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot)).toNat +
                (s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow)).toNat < 2 ^ 64)
    (hUnlGe   : s.slot ≥ s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) +
                         s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow))
    (hSlotL   : slotL.toNat < 8) (hSlotS : slotS.toNat < 8)
    (hClkOk   : Program.getClockSlot s = .ok s.slot sClk)
    (hClkWD   : sClk.readU64 (mkt.dataPtr + MktOff.windDownSlot) = s.readU64 (mkt.dataPtr + MktOff.windDownSlot))
    (hClkEW   : sClk.readU64 (mkt.dataPtr + MktOff.exitWindow) = s.readU64 (mkt.dataPtr + MktOff.exitWindow))
    (hClkFindL : Program.findLegLoop pflL.dataPtr (sClk.readU64 (mkt.dataPtr + MktOff.marketId)) 0 sClk = .ok slotL sClk)
    (hClkFindS : Program.findLegLoop pflS.dataPtr (sClk.readU64 (mkt.dataPtr + MktOff.marketId)) 0 sClk = .ok slotS sClk)
    (hClkMktL : accKey sClk mkt = readPubkey sClk (Program.legPtrAt pflL.dataPtr slotL + LegOff.market))
    (hClkMktS : accKey sClk mkt = readPubkey sClk (Program.legPtrAt pflS.dataPtr slotS + LegOff.market))
    (hSideReq : ((sClk.readU8 (Program.legPtrAt pflL.dataPtr slotL + LegOff.side) == SIDE_LONG) &&
                 (sClk.readU8 (Program.legPtrAt pflS.dataPtr slotS + LegOff.side) == SIDE_SHORT)) = true)
    (hSetLOk  : Program.settleAndRefreshLeg dex.dataPtr mkt.dataPtr pflL.dataPtr slotL s.slot false true sClk = .ok wL sL1)
    (hSetSOk  : Program.settleAndRefreshLeg dex.dataPtr mkt.dataPtr pflS.dataPtr slotS s.slot false true sL1 = .ok wS sS1)
    (hTailOk  :
      (do
        let rLegL ← loadU64 (Program.legPtrAt pflL.dataPtr slotL) LegOff.rawBasis
        let rLegS ← loadU64 (Program.legPtrAt pflS.dataPtr slotS) LegOff.rawBasis
        let oiL ← loadU64 mkt.dataPtr MktOff.oiLong
        let oiS ← loadU64 mkt.dataPtr MktOff.oiShort
        let rMktL ← loadU64 mkt.dataPtr MktOff.rawBasisLong
        let rMktS ← loadU64 mkt.dataPtr MktOff.rawBasisShort
        SolanaM.require (rLegL > 0 && rLegS > 0 && rMktL > 0 && rMktS > 0 && oiL > 0 && oiS > 0) PErr.nonzeroOi
        let capL ←
          if oiL == rMktL then pure (if rLegL < oiL then rLegL else oiL)
          else do let c ← Math.mulDiv64 rLegL oiL rMktL; pure (if c < oiL then c else oiL)
        let capS ←
          if oiS == rMktS then pure (if rLegS < oiS then rLegS else oiS)
          else do let c ← Math.mulDiv64 rLegS oiS rMktS; pure (if c < oiS then c else oiS)
        let q := if capL < capS then capL else capS
        SolanaM.require (q > 0) PErr.invalidParams
        let redL ← Program.sideCapAndRedU64 oiL rMktL rLegL q
        let redS ← Program.sideCapAndRedU64 oiS rMktS rLegS q
        Program.bilateralReduceCore mkt.dataPtr pflL.dataPtr pflS.dataPtr slotL slotS q redL redS s.slot false true
        Program.freeLegIfEmpty pflL.dataPtr slotL
        Program.freeLegIfEmpty pflS.dataPtr slotS
        LeanSVM.log64 EvtTag.forceClose (sClk.readU64 (mkt.dataPtr + MktOff.marketId)) q (oiL - q) s.slot) sS1 = .ok () sFin) :
    Program.handleForceClosePair input s = .ok () sFin := by
  unfold Program.handleForceClosePair
  refine step_ok hParse
    (step_ok ((prog_requireWritable_ok_iff dex s s).mpr ⟨hDexWr, rfl⟩)
    (step_ok ((prog_requireWritable_ok_iff mkt s s).mpr ⟨hMktWr, rfl⟩)
    (step_ok ((prog_requireWritable_ok_iff pflL s s).mpr ⟨hFLWr, rfl⟩)
    (step_ok ((prog_requireWritable_ok_iff pflS s s).mpr ⟨hFSWr, rfl⟩)
    (step_ok ((prog_requireKeyNe_ok_iff ..).mpr ⟨hPflNe, rfl⟩) ?_)))))
  refine step_ok ((prog_checkOwnedMagic_ok_iff dex progId DexOff.size MAGIC_DEX s s).mpr ⟨hDexOwn, hDexLen, hDexMag, rfl⟩)
    (step_ok ((prog_checkOwnedMagic_ok_iff mkt progId MktOff.size MAGIC_MARKET s s).mpr ⟨hMktOwn, hMktLen, hMktMag, rfl⟩)
    (step_ok ((prog_checkOwnedMagic_ok_iff pflL progId PflOff.size MAGIC_PORTFOLIO s s).mpr ⟨hFLOwn, hFLLen, hFLMag, rfl⟩)
    (step_ok ((prog_checkOwnedMagic_ok_iff pflS progId PflOff.size MAGIC_PORTFOLIO s s).mpr ⟨hFSOwn, hFSLen, hFSMag, rfl⟩)
    (step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hMktDex, rfl⟩)
    (step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hFLDex, rfl⟩)
    (step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hFSDex, rfl⟩)
    (step_ld8 (step_req (beq_iff_eq.mpr hWD)
    (step_ok hClkOk (step_ld64 (step_ld64 ?_)))))))))))
  rw [hClkWD, hClkEW]
  refine step_ok ((checkedAdd64_ok_iff ..).mpr ⟨hUnlOv, rfl, u64_add_toNat_noWrap hUnlOv, rfl⟩)
    (step_req (decide_eq_true hUnlGe) (step_ld64 (step_ok hClkFindL (step_ok hClkFindS
    (step_req (by rw [decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hSlotL), decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hSlotS)]; rfl) ?_)))))
  refine step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hClkMktL, rfl⟩) ?_
  refine step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hClkMktS, rfl⟩) ?_
  refine step_ld8 ?_
  refine step_ld8 ?_
  refine step_req hSideReq ?_
  refine step_ok hSetLOk ?_
  refine step_ok hSetSOk ?_
  exact hTailOk

private theorem op15_settlePair_succeeds {s : SvmState}
    {dex mkt pflL pflS : AccountView} {slotL slotS : UInt64}
    (hSpLo    : 320 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat)
    (hMktHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hFLHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflL).toNat)
    (hFSHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflS).toNat)
    (hDNW     : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW     : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hFLNW    : (AccountView.dataPtr pflL).toNat + PflOff.size.toNat < 2 ^ 64)
    (hFSNW    : (AccountView.dataPtr pflS).toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDL  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pflL) PflOff.size)
    (hDisjDS  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pflS) PflOff.size)
    (hDisjML  : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pflL) PflOff.size)
    (hDisjMS  : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pflS) PflOff.size)
    (hDisjLS  : spansDisjoint (AccountView.dataPtr pflL) PflOff.size (AccountView.dataPtr pflS) PflOff.size)
    (hWD      : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN)
    (hSlotL   : slotL.toNat < 8) (hSlotS : slotS.toNat < 8)
    (hActL    : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.active) ≠ 0)
    (hMidL    : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.marketId) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirstL  : ∀ j : Nat, j < slotL.toNat →
                  s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) (UInt64.ofNat j) + LegOff.active) = 0 ∨
                  s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) (UInt64.ofNat j) + LegOff.marketId) ≠
                    s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hMktL    : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.market))
    (hSideL   : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.side) = SIDE_LONG)
    (hRawLPos : 0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat)
    (hEntryKL : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.entryK) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.kLong))
    (hActS    : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.active) ≠ 0)
    (hMidS    : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.marketId) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirstS  : ∀ j : Nat, j < slotS.toNat →
                  s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) (UInt64.ofNat j) + LegOff.active) = 0 ∨
                  s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) (UInt64.ofNat j) + LegOff.marketId) ≠
                    s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hMktS    : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.market))
    (hSideS   : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.side) = SIDE_SHORT)
    (hRawSPos : 0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat)
    (hEntryKS : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.entryK) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.kShort))
    (hOiLPos  : 0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat)
    (hOiLLeR  : (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat)
    (hAdlLLe  : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe  : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hPnlSum  : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.totalPosPnl)).toNat)
    (hResGe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat)
    (hTCapOv  : (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat < 2 ^ 64)
    (hLockLeL : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.lockedMm)).toNat ≤
                  (s.readU64 (AccountView.dataPtr pflL + PflOff.totalLockedMm)).toNat)
    (hCapLkL  : (s.readU64 (AccountView.dataPtr pflL + PflOff.capital)).toNat +
                (s.readU64 (AccountView.dataPtr pflL + PflOff.totalLockedMm)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat < 2 ^ 64)
    (hLockLeS : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.lockedMm)).toNat ≤
                  (s.readU64 (AccountView.dataPtr pflS + PflOff.totalLockedMm)).toNat)
    (hCapLkS  : (s.readU64 (AccountView.dataPtr pflS + PflOff.capital)).toNat +
                (s.readU64 (AccountView.dataPtr pflS + PflOff.totalLockedMm)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat < 2 ^ 64)
    (hSyncL   : LegSyncBounds (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) slotL
                  (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)) s)
    (hSyncS   : LegSyncBounds (AccountView.dataPtr mkt) (AccountView.dataPtr pflS) slotS
                  (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)) s)
    (hMktKeyHi : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64) :
    let mData := AccountView.dataPtr mkt
    let fLData := AccountView.dataPtr pflL
    let fSData := AccountView.dataPtr pflS
    let rawL0 := s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)
    let rawS0 := s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)
    ∃ sClk sL1 sS1 wL wS,
      Program.getClockSlot s = .ok s.slot sClk ∧
      sClk.readU64 (mData + MktOff.windDownSlot) = s.readU64 (mData + MktOff.windDownSlot) ∧
      sClk.readU64 (mData + MktOff.exitWindow) = s.readU64 (mData + MktOff.exitWindow) ∧
      Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotL sClk ∧
      Program.findLegLoop fSData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotS sClk ∧
      accKey sClk mkt = readPubkey sClk (Program.legPtrAt fLData slotL + LegOff.market) ∧
      accKey sClk mkt = readPubkey sClk (Program.legPtrAt fSData slotS + LegOff.market) ∧
      ((sClk.readU8 (Program.legPtrAt fLData slotL + LegOff.side) == SIDE_LONG) &&
       (sClk.readU8 (Program.legPtrAt fSData slotS + LegOff.side) == SIDE_SHORT)) = true ∧
      Program.settleAndRefreshLeg dex.dataPtr mData fLData slotL s.slot false true sClk = .ok wL sL1 ∧
      Program.settleAndRefreshLeg dex.dataPtr mData fSData slotS s.slot false true sL1 = .ok wS sS1 ∧
      184 ≤ sS1.stackSp.toNat ∧ sS1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ (o : UInt64), o.toNat + 8 ≤ 400 → (o.toNat + 8 ≤ 176 ∨ (184 ≤ o.toNat ∧ o.toNat + 8 ≤ 192) ∨ 200 ≤ o.toNat) →
        sS1.readU64 (mData + o) = s.readU64 (mData + o)) ∧
      sS1.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG ∧
      sS1.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT ∧
      sS1.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) = rawL0 ∧
      sS1.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) = rawS0 ∧
      LegSyncBounds mData fLData slotL rawL0 sS1 ∧
      LegSyncBounds mData fSData slotS rawS0 sS1 := by
  intro mData fLData fSData rawL0 rawS0
  let dData := AccountView.dataPtr dex
  let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
  have hDHi : STACK_MEM_HI.toNat ≤ dData.toNat := hDexHi
  have hMHi : STACK_MEM_HI.toNat ≤ mData.toNat := hMktHi
  have hFLHi' : STACK_MEM_HI.toNat ≤ fLData.toNat := hFLHi
  have hFSHi' : STACK_MEM_HI.toNat ≤ fSData.toNat := hFSHi
  have hDNW' : dData.toNat + DexOff.size.toNat < 2 ^ 64 := hDNW
  have hMNW' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hMNW
  have hFLNW' : fLData.toNat + PflOff.size.toNat < 2 ^ 64 := hFLNW
  have hFSNW' : fSData.toNat + PflOff.size.toNat < 2 ^ 64 := hFSNW
  have hDisjDM' : spansDisjoint dData DexOff.size mData MktOff.size := hDisjDM
  have hDisjDL' : spansDisjoint dData DexOff.size fLData PflOff.size := hDisjDL
  have hDisjDS' : spansDisjoint dData DexOff.size fSData PflOff.size := hDisjDS
  have hDisjML' : spansDisjoint mData MktOff.size fLData PflOff.size := hDisjML
  have hDisjMS' : spansDisjoint mData MktOff.size fSData PflOff.size := hDisjMS
  have hDisjLS' : spansDisjoint fLData PflOff.size fSData PflOff.size := hDisjLS
  have hDSz : DexOff.size.toNat = 128 := rfl; have hMSz : MktOff.size.toNat = 400 := rfl
  have hFSz : PflOff.size.toNat = 976 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hOiLPos' : 0 < (s.readU64 (mData + MktOff.oiLong)).toNat := hOiLPos
  have hOiLLeR' : (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat := hOiLLeR
  have hPnlSum' : (s.readU64 (lpL + LegOff.posPnl)).toNat + (s.readU64 (lpS + LegOff.posPnl)).toNat ≤
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat := hPnlSum
  have hTCapOv' : (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (lpL + LegOff.posPnl)).toNat +
      (s.readU64 (lpS + LegOff.posPnl)).toNat < 2 ^ 64 := hTCapOv
  have hLpLN : lpL.toNat = fLData.toNat + 144 + slotL.toNat * 104 := legPtrAt_u64_eq fLData slotL hFLNW' hSlotL
  have hLpSN : lpS.toNat = fSData.toNat + 144 + slotS.toNat * 104 := legPtrAt_u64_eq fSData slotS hFSNW' hSlotS
  obtain ⟨sClk, hClkOk, hClkSp, _, _, _, hClkHi⟩ := program_getClockSlot_succeeds s (by omega) hSpHi
  have hClkSpN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by
    rw [hClkSp]; have : (40 : UInt64).toNat = 40 := rfl; exact u64_sub_toNat_noWrap (by omega)
  have hClkRd64 : ∀ (b o : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
      sClk.readU64 (b + o) = s.readU64 (b + o) := fun b o hb hnw =>
    readU64_of_eqHi hClkHi (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hClkRd8 : ∀ (b o : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat < 2 ^ 64 →
      sClk.readU8 (b + o) = s.readU8 (b + o) := fun b o hb hnw =>
    hClkHi (b + o) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hClkFindL : Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotL sClk := by
    rw [hClkRd64 mData MktOff.marketId hMHi (by have : MktOff.marketId.toNat + 8 ≤ 400 := (by decide); omega)]
    exact findLegLoop_succeeds fLData _ sClk slotL hSlotL
      (by rw [hClkRd8 lpL LegOff.active (by omega) (by have : LegOff.active.toNat < 104 := (by decide); omega)]; exact hActL)
      (by rw [hClkRd64 lpL LegOff.marketId (by omega) (by have : LegOff.marketId.toNat + 8 ≤ 104 := (by decide); omega)]; exact hMidL)
      (fun j hj => by
        have hLpJ := legPtrAt_toNat_le fLData j (Nat.le_of_lt hFLNW') (by omega)
        rw [hClkRd8 _ LegOff.active (by omega) (by have : LegOff.active.toNat < 104 := (by decide); omega),
            hClkRd64 _ LegOff.marketId (by omega) (by have : LegOff.marketId.toNat + 8 ≤ 104 := (by decide); omega)]
        exact hFirstL j hj)
  have hClkFindS : Program.findLegLoop fSData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotS sClk := by
    rw [hClkRd64 mData MktOff.marketId hMHi (by have : MktOff.marketId.toNat + 8 ≤ 400 := (by decide); omega)]
    exact findLegLoop_succeeds fSData _ sClk slotS hSlotS
      (by rw [hClkRd8 lpS LegOff.active (by omega) (by have : LegOff.active.toNat < 104 := (by decide); omega)]; exact hActS)
      (by rw [hClkRd64 lpS LegOff.marketId (by omega) (by have : LegOff.marketId.toNat + 8 ≤ 104 := (by decide); omega)]; exact hMidS)
      (fun j hj => by
        have hLpJ := legPtrAt_toNat_le fSData j (Nat.le_of_lt hFSNW') (by omega)
        rw [hClkRd8 _ LegOff.active (by omega) (by have : LegOff.active.toNat < 104 := (by decide); omega),
            hClkRd64 _ LegOff.marketId (by omega) (by have : LegOff.marketId.toNat + 8 ≤ 104 := (by decide); omega)]
        exact hFirstS j hj)
  have hClkSideL : sClk.readU8 (lpL + LegOff.side) = SIDE_LONG :=
    (hClkRd8 lpL LegOff.side (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega)).trans hSideL
  have hClkRawL : sClk.readU64 (lpL + LegOff.rawBasis) = rawL0 :=
    hClkRd64 lpL LegOff.rawBasis (by omega) (by have : LegOff.rawBasis.toNat + 8 ≤ 104 := (by decide); omega)
  have hClkMktL : accKey sClk mkt = readPubkey sClk (lpL + LegOff.market) := by
    have hLegMktLt : LegOff.market.toNat + 32 ≤ 104 := by decide
    unfold accKey
    rw [readPubkey_of_eqHi hClkHi hMktKeyHi.1 hMktKeyHi.2,
        readPubkey_of_eqHi hClkHi (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)]
    exact hMktL
  have hClkMktS : accKey sClk mkt = readPubkey sClk (lpS + LegOff.market) := by
    have hLegMktLt : LegOff.market.toNat + 32 ≤ 104 := by decide
    unfold accKey
    rw [readPubkey_of_eqHi hClkHi hMktKeyHi.1 hMktKeyHi.2,
        readPubkey_of_eqHi hClkHi (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)]
    exact hMktS
  have hSideReq :
      ((sClk.readU8 (lpL + LegOff.side) == SIDE_LONG) &&
       (sClk.readU8 (lpS + LegOff.side) == SIDE_SHORT)) = true := by
    have hLegSideLt : LegOff.side.toNat < 104 := by decide
    rw [hClkSideL, (hClkRd8 lpS LegOff.side (by omega) (by omega)).trans hSideS]
    rfl
  have hClkMkt64 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 → sClk.readU64 (mData + o) = s.readU64 (mData + o) :=
    fun o ho => hClkRd64 mData o hMHi (by omega)
  have hClkDex64 : ∀ (o : UInt64), o.toNat + 8 ≤ 128 → sClk.readU64 (dData + o) = s.readU64 (dData + o) :=
    fun o ho => hClkRd64 dData o hDHi (by omega)
  have hClkFL64 : ∀ (o : UInt64), o.toNat + 8 ≤ 976 → sClk.readU64 (fLData + o) = s.readU64 (fLData + o) :=
    fun o ho => hClkRd64 fLData o hFLHi' (by omega)
  have hClkLpL64 : ∀ (o : UInt64), o.toNat + 8 ≤ 104 → sClk.readU64 (lpL + o) = s.readU64 (lpL + o) :=
    fun o ho => hClkRd64 lpL o (by omega) (by omega)
  obtain ⟨wL, sL1, hSetLOk, hSpL1Lo, hSpL1Hi, hL1Out, hL1ResGe, hL1TPGe, hL1TCLe, hL1SideL, hL1RawL, hL1BMmL, hL1BImL, hL1LkLeL, hL1CapLkL⟩ :=
    settleAndRefreshLeg_windDown_succeeds (dData := dData) (mData := mData) (fData := fLData) (slotIdx := slotL) (curSlot := s.slot) (rawMax := rawL0) (allowBankrupt := true) (s := sClk)
      (by omega) (by omega) hDHi hDNW' hMHi hMNW' hFLHi' hFLNW' hDisjDM' hDisjDL' hDisjML' hSlotL
      ((hClkRd8 mData MktOff.status hMHi (by have : MktOff.status.toNat < 400 := (by decide); omega)).trans hWD)
      (by rw [hClkMkt64 MktOff.rawBasisLong (by decide)]; omega)
      (by rw [hClkSideL]; decide) (by rw [hClkRawL]; exact hRawLPos) (by rw [hClkRawL]; exact Nat.le_refl _)
      (by rw [hClkSideL, show (SIDE_LONG == SIDE_LONG) = true from rfl]; simp only [↓reduceIte]; rw [hClkLpL64 LegOff.entryK (by decide), hClkMkt64 MktOff.kLong (by decide)]; exact hEntryKL)
      (by rw [hClkSideL, show (SIDE_LONG == SIDE_LONG) = true from rfl]; simp only [↓reduceIte]; rw [hClkMkt64 MktOff.adlLong (by decide)]; exact hAdlLLe)
      (by rw [hClkLpL64 LegOff.posPnl (by decide), hClkMkt64 MktOff.totalPosPnl (by decide)]; omega)
      (by rw [hClkMkt64 MktOff.realizedPool (by decide), hClkDex64 DexOff.totalResidual (by decide)]; exact hResGe)
      (by rw [hClkFL64 PflOff.capital (by decide), hClkFL64 PflOff.totalLockedMm (by decide), hClkLpL64 LegOff.posPnl (by decide)]; exact hCapLkL)
      (by rw [hClkDex64 DexOff.totalCapital (by decide), hClkLpL64 LegOff.posPnl (by decide)]; omega)
      (by rw [hClkMkt64 MktOff.markPrice (by decide)]; exact hSyncL.1)
      (by rw [hClkMkt64 MktOff.markPrice (by decide), hClkMkt64 MktOff.mmBps (by decide)]; exact hSyncL.2.1)
      (by rw [hClkMkt64 MktOff.markPrice (by decide), hClkMkt64 MktOff.imBps (by decide)]; exact hSyncL.2.2.1)
      (by dsimp only; rw [hClkFL64 PflOff.totalMm (by decide), hClkLpL64 LegOff.cachedMm (by decide), hClkMkt64 MktOff.markPrice (by decide), hClkMkt64 MktOff.mmBps (by decide), hClkMkt64 MktOff.minMm (by decide)]; exact hSyncL.2.2.2.1)
      (by dsimp only; rw [hClkFL64 PflOff.totalIm (by decide), hClkLpL64 LegOff.cachedIm (by decide), hClkMkt64 MktOff.markPrice (by decide), hClkMkt64 MktOff.imBps (by decide), hClkMkt64 MktOff.minMm (by decide)]; exact hSyncL.2.2.2.2.1)
      (by rw [hClkLpL64 LegOff.lockedMm (by decide), hClkFL64 PflOff.totalLockedMm (by decide)]; exact hLockLeL)
  obtain ⟨hL1EqClk_FS, hL1Mkt64', hL1St'⟩ :=
    settle_frame_helpers hDNW' hMHi hMNW' hFSHi' hDisjDM' hDisjDS' hDisjMS' hDisjML' hDisjLS' hL1Out
  have hL1EqS_FS : ∀ x : UInt64, inSpan fSData PflOff.size x → sL1.mem x = s.mem x := fun x hx =>
    (hL1EqClk_FS x hx).trans (hClkHi x (by have := hx.1; omega))
  have hL1Mkt64 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 → (o.toNat + 8 ≤ 176 ∨ (184 ≤ o.toNat ∧ o.toNat + 8 ≤ 192) ∨ 200 ≤ o.toNat) →
      sL1.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep =>
    (hL1Mkt64' o ho hsep).trans (hClkMkt64 o ho)
  have hL1FS64 : ∀ (o : UInt64), o.toNat + 8 ≤ 976 → sL1.readU64 (fSData + o) = s.readU64 (fSData + o) := fun o ho => by
    have := u64_add_toNat_noWrap (a := fSData) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hL1EqS_FS x ⟨by have := hx.1; omega, by have := hx.2; omega⟩
  have hL1LpS64 : ∀ (o : UInt64), o.toNat + 8 ≤ 104 → sL1.readU64 (lpS + o) = s.readU64 (lpS + o) := fun o ho => by
    have := u64_add_toNat_noWrap (a := lpS) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hL1EqS_FS x ⟨by have := hx.1; omega, by have := hx.2; omega⟩
  have hL1SideS : sL1.readU8 (lpS + LegOff.side) = SIDE_SHORT := by
    have : LegOff.side.toNat = 1 := rfl; have := u64_add_toNat_noWrap (a := lpS) (b := LegOff.side) (by omega)
    exact (hL1EqS_FS _ ⟨by omega, by omega⟩).trans hSideS
  have hL1WD : sL1.readU8 (mData + MktOff.status) = STATUS_WINDDOWN :=
    hL1St'.trans ((hClkRd8 mData MktOff.status hMHi (by have : MktOff.status.toNat < 400 := (by decide); omega)).trans hWD)
  obtain ⟨wS, sS1, hSetSOk, hSpS1Lo, hSpS1Hi, hS1Out, _, _, _, hS1SideS, hS1RawS, hS1BMmS, hS1BImS, hS1LkLeS, hS1CapLkS⟩ :=
    settleAndRefreshLeg_windDown_succeeds (dData := dData) (mData := mData) (fData := fSData) (slotIdx := slotS) (curSlot := s.slot) (rawMax := rawS0) (allowBankrupt := true) (s := sL1)
      (by omega) (by omega) hDHi hDNW' hMHi hMNW' hFSHi' hFSNW' hDisjDM' hDisjDS' hDisjMS' hSlotS hL1WD
      (by rw [hL1Mkt64 MktOff.rawBasisLong (by decide) (by decide)]; omega)
      (by rw [hL1SideS]; decide) (by rw [hL1LpS64 LegOff.rawBasis (by decide)]; exact hRawSPos)
      (by rw [hL1LpS64 LegOff.rawBasis (by decide)]; exact Nat.le_refl _)
      (by rw [hL1SideS, show (SIDE_SHORT == SIDE_LONG) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hL1LpS64 LegOff.entryK (by decide), hL1Mkt64 MktOff.kShort (by decide) (by decide)]; exact hEntryKS)
      (by rw [hL1SideS, show (SIDE_SHORT == SIDE_LONG) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hL1Mkt64 MktOff.adlShort (by decide) (by decide)]; exact hAdlSLe)
      (by rw [hL1LpS64 LegOff.posPnl (by decide)]; rw [hClkLpL64 LegOff.posPnl (by decide), hClkMkt64 MktOff.totalPosPnl (by decide)] at hL1TPGe; omega)
      hL1ResGe
      (by rw [hL1FS64 PflOff.capital (by decide), hL1FS64 PflOff.totalLockedMm (by decide), hL1LpS64 LegOff.posPnl (by decide)]; exact hCapLkS)
      (by rw [hL1LpS64 LegOff.posPnl (by decide)]; rw [hClkDex64 DexOff.totalCapital (by decide), hClkLpL64 LegOff.posPnl (by decide)] at hL1TCLe; omega)
      (by rw [hL1Mkt64 MktOff.markPrice (by decide) (by decide)]; exact hSyncS.1)
      (by rw [hL1Mkt64 MktOff.markPrice (by decide) (by decide), hL1Mkt64 MktOff.mmBps (by decide) (by decide)]; exact hSyncS.2.1)
      (by rw [hL1Mkt64 MktOff.markPrice (by decide) (by decide), hL1Mkt64 MktOff.imBps (by decide) (by decide)]; exact hSyncS.2.2.1)
      (by dsimp only; rw [hL1FS64 PflOff.totalMm (by decide), hL1LpS64 LegOff.cachedMm (by decide), hL1Mkt64 MktOff.markPrice (by decide) (by decide), hL1Mkt64 MktOff.mmBps (by decide) (by decide), hL1Mkt64 MktOff.minMm (by decide) (by decide)]; exact hSyncS.2.2.2.1)
      (by dsimp only; rw [hL1FS64 PflOff.totalIm (by decide), hL1LpS64 LegOff.cachedIm (by decide), hL1Mkt64 MktOff.markPrice (by decide) (by decide), hL1Mkt64 MktOff.imBps (by decide) (by decide), hL1Mkt64 MktOff.minMm (by decide) (by decide)]; exact hSyncS.2.2.2.2.1)
      (by rw [hL1LpS64 LegOff.lockedMm (by decide), hL1FS64 PflOff.totalLockedMm (by decide)]; exact hLockLeS)
  obtain ⟨hS1EqL1_FL, hS1Mkt64', _⟩ :=
    settle_frame_helpers hDNW' hMHi hMNW' hFLHi' hDisjDM' hDisjDL' hDisjML' hDisjMS' (spansDisjoint_symm hDisjLS') hS1Out
  have hS1Mkt64 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 → (o.toNat + 8 ≤ 176 ∨ (184 ≤ o.toNat ∧ o.toNat + 8 ≤ 192) ∨ 200 ≤ o.toNat) →
      sS1.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep =>
    (hS1Mkt64' o ho hsep).trans (hL1Mkt64 o ho hsep)
  have hS1SideL : sS1.readU8 (lpL + LegOff.side) = SIDE_LONG := by
    have : LegOff.side.toNat = 1 := rfl; have := u64_add_toNat_noWrap (a := lpL) (b := LegOff.side) (by omega)
    exact (hS1EqL1_FL _ ⟨by omega, by omega⟩).trans (hL1SideL.trans hClkSideL)
  have hS1RawL : sS1.readU64 (lpL + LegOff.rawBasis) = rawL0 := by
    have : LegOff.rawBasis.toNat = 48 := rfl; have := u64_add_toNat_noWrap (a := lpL) (b := LegOff.rawBasis) (by omega)
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => hS1EqL1_FL x ⟨by have := hx.1; omega, by have := hx.2; omega⟩).trans (hL1RawL.trans hClkRawL)
  have hS1RawS' : sS1.readU64 (lpS + LegOff.rawBasis) = rawS0 := hS1RawS.trans (hL1LpS64 LegOff.rawBasis (by decide))
  have hS1SideS' : sS1.readU8 (lpS + LegOff.side) = SIDE_SHORT := hS1SideS.trans hL1SideS
  have hS1FL64 : ∀ (b o : UInt64), fLData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fLData.toNat + 976 →
      sS1.readU64 (b + o) = sL1.readU64 (b + o) := fun b o hlo hhi => by
    have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hS1EqL1_FL x ⟨by have := hx.1; omega, by have := hx.2; omega⟩
  refine ⟨sClk, sL1, sS1, wL, wS, hClkOk, hClkMkt64 MktOff.windDownSlot (by decide), hClkMkt64 MktOff.exitWindow (by decide),
    hClkFindL, hClkFindS, hClkMktL, hClkMktS, hSideReq, hSetLOk, hSetSOk,
    by omega, by omega, hS1Mkt64, hS1SideL, hS1SideS', hS1RawL, hS1RawS', ?_, ?_⟩
  · exact ⟨by rw [hS1Mkt64 MktOff.markPrice (by decide) (by decide)]; exact hSyncL.1,
     by rw [hS1Mkt64 MktOff.markPrice (by decide) (by decide), hS1Mkt64 MktOff.mmBps (by decide) (by decide)]; exact hSyncL.2.1,
     by rw [hS1Mkt64 MktOff.markPrice (by decide) (by decide), hS1Mkt64 MktOff.imBps (by decide) (by decide)]; exact hSyncL.2.2.1,
     by rw [hS1FL64 fLData PflOff.totalMm (Nat.le_refl _) (by have : PflOff.totalMm.toNat = 96 := rfl; omega),
          hS1FL64 lpL LegOff.cachedMm (by omega) (by have : LegOff.cachedMm.toNat = 72 := rfl; omega),
          hL1BMmL, hClkFL64 PflOff.totalMm (by decide), hClkLpL64 LegOff.cachedMm (by decide),
          hS1Mkt64 MktOff.markPrice (by decide) (by decide), hS1Mkt64 MktOff.mmBps (by decide) (by decide),
          hS1Mkt64 MktOff.minMm (by decide) (by decide)]; exact hSyncL.2.2.2.1,
     by rw [hS1FL64 fLData PflOff.totalIm (Nat.le_refl _) (by have : PflOff.totalIm.toNat = 104 := rfl; omega),
          hS1FL64 lpL LegOff.cachedIm (by omega) (by have : LegOff.cachedIm.toNat = 80 := rfl; omega),
          hL1BImL, hClkFL64 PflOff.totalIm (by decide), hClkLpL64 LegOff.cachedIm (by decide),
          hS1Mkt64 MktOff.markPrice (by decide) (by decide), hS1Mkt64 MktOff.imBps (by decide) (by decide),
          hS1Mkt64 MktOff.minMm (by decide) (by decide)]; exact hSyncL.2.2.2.2.1,
     by rw [hS1FL64 lpL LegOff.lockedMm (by omega) (by have : LegOff.lockedMm.toNat = 96 := rfl; omega),
            hS1FL64 fLData PflOff.totalLockedMm (Nat.le_refl _) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)]; exact hL1LkLeL,
     by rw [hS1FL64 fLData PflOff.capital (Nat.le_refl _) (by have : PflOff.capital.toNat = 88 := rfl; omega),
            hS1FL64 fLData PflOff.totalLockedMm (Nat.le_refl _) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)]; exact hL1CapLkL⟩
  · exact ⟨by rw [hS1Mkt64 MktOff.markPrice (by decide) (by decide)]; exact hSyncS.1,
     by rw [hS1Mkt64 MktOff.markPrice (by decide) (by decide), hS1Mkt64 MktOff.mmBps (by decide) (by decide)]; exact hSyncS.2.1,
     by rw [hS1Mkt64 MktOff.markPrice (by decide) (by decide), hS1Mkt64 MktOff.imBps (by decide) (by decide)]; exact hSyncS.2.2.1,
     by rw [hS1BMmS, hL1FS64 PflOff.totalMm (by decide), hL1LpS64 LegOff.cachedMm (by decide),
          hS1Mkt64 MktOff.markPrice (by decide) (by decide), hS1Mkt64 MktOff.mmBps (by decide) (by decide),
          hS1Mkt64 MktOff.minMm (by decide) (by decide)]; exact hSyncS.2.2.2.1,
     by rw [hS1BImS, hL1FS64 PflOff.totalIm (by decide), hL1LpS64 LegOff.cachedIm (by decide),
          hS1Mkt64 MktOff.markPrice (by decide) (by decide), hS1Mkt64 MktOff.imBps (by decide) (by decide),
          hS1Mkt64 MktOff.minMm (by decide) (by decide)]; exact hSyncS.2.2.2.2.1,
     hS1LkLeS, hS1CapLkS⟩

/-- **Stage 2 (`op15_forceClosePair_succeeds` — Constructive on Compiled `Program.handleForceClosePair` & `Program.dispatch`)**:
    Whenever a wind-down market's exit window has elapsed (`windDownSlot + exitWindow ≤ s.slot`) and two distinct
    portfolios `(pflL, pflS)` hold active opposing legs (`SIDE_LONG` with `rawL > 0`, `SIDE_SHORT` with `rawS > 0`)
    already settled against frozen wind-down `(kLong, kShort)` on a well-formed solvent market (healthy OR partially
    ADL'd, healthy OR deficit mode, zero OR positive pending PnL):
    executing compiled `Program.handleForceClosePair input s` (and `Program.dispatch input s` on `IxOp.forceClosePair`)
    **UNCONDITIONALLY SUCCEEDS** and **STRICTLY REDUCES MARKET OI** (`oiLong' = oiLong - q < oiLong` and
    `oiShort' = oiShort - q < oiShort` for some `q ≥ 1`)! -/
theorem op15_forceClosePair_succeeds {input : Ptr} {s : SvmState}
    {dex mkt pflL pflS : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {slotL slotS : UInt64}
    (hParse   : parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s)
    (hSpLo    : 320 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat)
    (hMktHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hFLHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflL).toNat)
    (hFSHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflS).toNat)
    (hDNW     : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW     : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hFLNW    : (AccountView.dataPtr pflL).toNat + PflOff.size.toNat < 2 ^ 64)
    (hFSNW    : (AccountView.dataPtr pflS).toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDL  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pflL) PflOff.size)
    (hDisjDS  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pflS) PflOff.size)
    (hDisjML  : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pflL) PflOff.size)
    (hDisjMS  : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pflS) PflOff.size)
    (hDisjLS  : spansDisjoint (AccountView.dataPtr pflL) PflOff.size (AccountView.dataPtr pflS) PflOff.size)
    (hDexWr   : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0)
    (hMktWr   : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hFLWr    : s.readU8 (pflL + ABI.accIsWritableOffset) ≠ 0)
    (hFSWr    : s.readU8 (pflS + ABI.accIsWritableOffset) ≠ 0)
    (hPflNe   : accKey s pflL ≠ accKey s pflS)
    (hDexOwn  : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMag  : s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX)
    (hMktOwn  : accOwner s mkt = readPubkey s progId) (hMktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMktMag  : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hFLOwn   : accOwner s pflL = readPubkey s progId) (hFLLen : s.readU64 (pflL + ABI.accDataLenOffset) = PflOff.size)
    (hFLMag   : s.readU32 (AccountView.dataPtr pflL + 0) = MAGIC_PORTFOLIO)
    (hFSOwn   : accOwner s pflS = readPubkey s progId) (hFSLen : s.readU64 (pflS + ABI.accDataLenOffset) = PflOff.size)
    (hFSMag   : s.readU32 (AccountView.dataPtr pflS + 0) = MAGIC_PORTFOLIO)
    (hMktDex  : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex))
    (hFLDex   : accKey s dex = readPubkey s (AccountView.dataPtr pflL + PflOff.dex))
    (hFSDex   : accKey s dex = readPubkey s (AccountView.dataPtr pflS + PflOff.dex))
    (hWD      : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN)
    (hUnlOv   : (s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot)).toNat +
                (s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow)).toNat < 2 ^ 64)
    (hUnlGe   : s.slot ≥ s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) +
                         s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow))
    (hSlotL   : slotL.toNat < 8) (hSlotS : slotS.toNat < 8)
    (hActL    : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.active) ≠ 0)
    (hMidL    : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.marketId) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirstL  : ∀ j : Nat, j < slotL.toNat →
                  s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) (UInt64.ofNat j) + LegOff.active) = 0 ∨
                  s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) (UInt64.ofNat j) + LegOff.marketId) ≠
                    s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hMktL    : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.market))
    (hSideL   : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.side) = SIDE_LONG)
    (hRawLPos : 0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat)
    (hEntryKL : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.entryK) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.kLong))
    (hActS    : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.active) ≠ 0)
    (hMidS    : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.marketId) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirstS  : ∀ j : Nat, j < slotS.toNat →
                  s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) (UInt64.ofNat j) + LegOff.active) = 0 ∨
                  s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) (UInt64.ofNat j) + LegOff.marketId) ≠
                    s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hMktS    : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.market))
    (hSideS   : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.side) = SIDE_SHORT)
    (hRawSPos : 0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat)
    (hEntryKS : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.entryK) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.kShort))
    (hOiLPos  : 0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat)
    (hOiSPos  : 0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat)
    (hOiLLeR  : (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat)
    (hOiSLeR  : (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat)
    (hLegLLeM : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat)
    (hLegSLeM : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat)
    (hAdlLLe  : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe  : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hActGe2  : 2 ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.activeLegs)).toNat)
    (hPnlSum  : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.totalPosPnl)).toNat)
    (hResGe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat)
    (hTCapOv  : (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat < 2 ^ 64)
    (hLockLeL : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.lockedMm)).toNat ≤
                  (s.readU64 (AccountView.dataPtr pflL + PflOff.totalLockedMm)).toNat)
    (hCapLkL  : (s.readU64 (AccountView.dataPtr pflL + PflOff.capital)).toNat +
                (s.readU64 (AccountView.dataPtr pflL + PflOff.totalLockedMm)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat < 2 ^ 64)
    (hLockLeS : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.lockedMm)).toNat ≤
                  (s.readU64 (AccountView.dataPtr pflS + PflOff.totalLockedMm)).toNat)
    (hCapLkS  : (s.readU64 (AccountView.dataPtr pflS + PflOff.capital)).toNat +
                (s.readU64 (AccountView.dataPtr pflS + PflOff.totalLockedMm)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat < 2 ^ 64)
    (hNotOvL  : ((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat *
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmOvL   : ((((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat *
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hImOvL   : ((((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat *
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.imBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hBMmOvL  : let lpL := Program.legPtrAt (AccountView.dataPtr pflL) slotL
                let baseMm := if s.readU64 (AccountView.dataPtr pflL + PflOff.totalMm) ≥ s.readU64 (lpL + LegOff.cachedMm)
                              then (s.readU64 (AccountView.dataPtr pflL + PflOff.totalMm) - s.readU64 (lpL + LegOff.cachedMm)).toNat else 0
                baseMm + specMarginUpper (s.readU64 (lpL + LegOff.rawBasis)) (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice))
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)) (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)) < 2 ^ 64)
    (hBImOvL  : let lpL := Program.legPtrAt (AccountView.dataPtr pflL) slotL
                let baseIm := if s.readU64 (AccountView.dataPtr pflL + PflOff.totalIm) ≥ s.readU64 (lpL + LegOff.cachedIm)
                              then (s.readU64 (AccountView.dataPtr pflL + PflOff.totalIm) - s.readU64 (lpL + LegOff.cachedIm)).toNat else 0
                baseIm + specMarginUpper (s.readU64 (lpL + LegOff.rawBasis)) (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice))
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.imBps)) (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)) < 2 ^ 64)
    (hNotOvS  : ((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat *
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmOvS   : ((((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat *
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hImOvS   : ((((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat *
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.imBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64)
    (hBMmOvS  : let lpS := Program.legPtrAt (AccountView.dataPtr pflS) slotS
                let baseMm := if s.readU64 (AccountView.dataPtr pflS + PflOff.totalMm) ≥ s.readU64 (lpS + LegOff.cachedMm)
                              then (s.readU64 (AccountView.dataPtr pflS + PflOff.totalMm) - s.readU64 (lpS + LegOff.cachedMm)).toNat else 0
                baseMm + specMarginUpper (s.readU64 (lpS + LegOff.rawBasis)) (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice))
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)) (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)) < 2 ^ 64)
    (hBImOvS  : let lpS := Program.legPtrAt (AccountView.dataPtr pflS) slotS
                let baseIm := if s.readU64 (AccountView.dataPtr pflS + PflOff.totalIm) ≥ s.readU64 (lpS + LegOff.cachedIm)
                              then (s.readU64 (AccountView.dataPtr pflS + PflOff.totalIm) - s.readU64 (lpS + LegOff.cachedIm)).toNat else 0
                baseIm + specMarginUpper (s.readU64 (lpS + LegOff.rawBasis)) (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice))
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.imBps)) (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)) < 2 ^ 64)
    (hMktKeyHi : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (hCapLPos  : 0 < mulDivNat (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat
                       (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat
                       (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat)
    (hCapSPos  : 0 < mulDivNat (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat
                       (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat
                       (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat) :
    let mData := AccountView.dataPtr mkt
    let oiL0  := s.readU64 (mData + MktOff.oiLong)
    let oiS0  := s.readU64 (mData + MktOff.oiShort)
    let rMktL0 := s.readU64 (mData + MktOff.rawBasisLong)
    let rMktS0 := s.readU64 (mData + MktOff.rawBasisShort)
    ∃ s', Program.handleForceClosePair input s = .ok () s' ∧
      (∀ n acc0, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
        ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.forceClosePair → Program.dispatch input s = .ok () s') ∧
      ∃ q redL redS : UInt64,
        0 < q.toNat ∧ q.toNat ≤ oiL0.toNat ∧ q.toNat ≤ oiS0.toNat ∧
        0 < redL.toNat ∧ redL.toNat ≤ rMktL0.toNat ∧
        0 < redS.toNat ∧ redS.toNat ≤ rMktS0.toNat ∧
        s'.readU64 (mData + MktOff.oiLong) = oiL0 - q ∧
        s'.readU64 (mData + MktOff.oiShort) = oiS0 - q ∧
        s'.readU64 (mData + MktOff.rawBasisLong) = rMktL0 - redL ∧
        s'.readU64 (mData + MktOff.rawBasisShort) = rMktS0 - redS ∧
        (s'.readU64 (mData + MktOff.oiLong)).toNat < oiL0.toNat ∧
        (s'.readU64 (mData + MktOff.oiShort)).toNat < oiS0.toNat ∧
        (s'.readU64 (mData + MktOff.rawBasisLong)).toNat < rMktL0.toNat ∧
        (s'.readU64 (mData + MktOff.rawBasisShort)).toNat < rMktS0.toNat ∧
        (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
        (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat := by
  intro mData oiL0 oiS0 rMktL0 rMktS0
  let fLData := AccountView.dataPtr pflL; let fSData := AccountView.dataPtr pflS
  let rawL0 := s.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)
  let rawS0 := s.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)
  obtain ⟨sClk, sL1, sS1, wL, wS, hClkOk, hClkWD, hClkEW, hClkFindL, hClkFindS, hClkMktL, hClkMktS, hSideReq,
      hSetLOk, hSetSOk, hSpS1Lo, hSpS1Hi, hS1Mkt64, hS1SideL, hS1SideS', hS1RawL, hS1RawS', hSyncL', hSyncS'⟩ :=
    op15_settlePair_succeeds hSpLo hSpHi hDexHi hMktHi hFLHi hFSHi hDNW hMNW hFLNW hFSNW
      hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS hWD hSlotL hSlotS
      hActL hMidL hFirstL hMktL hSideL hRawLPos hEntryKL
      hActS hMidS hFirstS hMktS hSideS hRawSPos hEntryKS
      hOiLPos hOiLLeR hAdlLLe hAdlSLe hPnlSum hResGe hTCapOv hLockLeL hCapLkL hLockLeS hCapLkS
      ⟨hNotOvL, hMmOvL, hImOvL, hBMmOvL, hBImOvL, hLockLeL, by omega⟩
      ⟨hNotOvS, hMmOvS, hImOvS, hBMmOvS, hBImOvS, hLockLeS, by omega⟩
      hMktKeyHi
  obtain ⟨sFin, q, redL, redS, hTailOk, hQPos, hQLeL, hQLeS, hRedLPos, hRedLLeM, hRedSPos, hRedSLeM,
    hFinOiL, hFinOiS, hFinRML, hFinRMS, hOiL'Le, hOiS'Le⟩ := op15_oiUpdateAndClose_succeeds
    (mData := mData) (fLData := fLData) (fSData := fSData) (slotL := slotL) (slotS := slotS)
    (curSlot := s.slot) (mid0 := sClk.readU64 (mData + MktOff.marketId)) (rawL0 := rawL0) (rawS0 := rawS0) (sS1 := sS1)
    (by omega) hSpS1Hi hMktHi hMNW hFLHi hFLNW hFSHi hFSNW hDisjML hDisjMS hDisjLS hSlotL hSlotS
    hS1SideL hS1SideS' hS1RawL hS1RawS' hRawLPos hRawSPos
    (by rw [hS1Mkt64 MktOff.oiLong (by decide) (by decide)]; exact hOiLPos)
    (by rw [hS1Mkt64 MktOff.oiShort (by decide) (by decide)]; exact hOiSPos)
    (by rw [hS1Mkt64 MktOff.oiLong (by decide) (by decide), hS1Mkt64 MktOff.rawBasisLong (by decide) (by decide)]; exact hOiLLeR)
    (by rw [hS1Mkt64 MktOff.oiShort (by decide) (by decide), hS1Mkt64 MktOff.rawBasisShort (by decide) (by decide)]; exact hOiSLeR)
    (by rw [hS1Mkt64 MktOff.rawBasisLong (by decide) (by decide)]; exact hLegLLeM)
    (by rw [hS1Mkt64 MktOff.rawBasisShort (by decide) (by decide)]; exact hLegSLeM)
    (by rw [hS1Mkt64 MktOff.adlLong (by decide) (by decide)]; exact hAdlLLe)
    (by rw [hS1Mkt64 MktOff.adlShort (by decide) (by decide)]; exact hAdlSLe)
    (by rw [hS1Mkt64 MktOff.activeLegs (by decide) (by decide)]; exact hActGe2)
    hSyncL' hSyncS'
    (by rw [hS1Mkt64 MktOff.oiLong (by decide) (by decide), hS1Mkt64 MktOff.rawBasisLong (by decide) (by decide)]; exact hCapLPos)
    (by rw [hS1Mkt64 MktOff.oiShort (by decide) (by decide), hS1Mkt64 MktOff.rawBasisShort (by decide) (by decide)]; exact hCapSPos)
  have hHandleOk : Program.handleForceClosePair input s = .ok () sFin :=
    op15_handleForceClosePair_exec hParse hDexWr hMktWr hFLWr hFSWr hPflNe
      hDexOwn hDexLen hDexMag hMktOwn hMktLen hMktMag hFLOwn hFLLen hFLMag hFSOwn hFSLen hFSMag
      hMktDex hFLDex hFSDex hWD hUnlOv hUnlGe hSlotL hSlotS hClkOk
      hClkWD hClkEW hClkFindL hClkFindS hClkMktL hClkMktS hSideReq hSetLOk hSetSOk hTailOk
  rw [hS1Mkt64 MktOff.oiLong (by decide) (by decide)] at hQLeL hFinOiL
  rw [hS1Mkt64 MktOff.oiShort (by decide) (by decide)] at hQLeS hFinOiS
  rw [hS1Mkt64 MktOff.rawBasisLong (by decide) (by decide)] at hRedLLeM hFinRML
  rw [hS1Mkt64 MktOff.rawBasisShort (by decide) (by decide)] at hRedSLeM hFinRMS
  exact ⟨sFin, hHandleOk, fun n acc0 hIx hIxLen hOp => by rw [(dispatch_eq_of_op hIx hIxLen).2.1 hOp]; exact hHandleOk,
    q, redL, redS, hQPos, hQLeL, hQLeS, hRedLPos, hRedLLeM, hRedSPos, hRedSLeM,
    hFinOiL, hFinOiS, hFinRML, hFinRMS,
    by rw [hFinOiL, u64_sub_toNat_noWrap hQLeL]; dsimp only [oiL0, mData]; omega,
    by rw [hFinOiS, u64_sub_toNat_noWrap hQLeS]; dsimp only [oiS0, mData]; omega,
    by rw [hFinRML, u64_sub_toNat_noWrap hRedLLeM]; dsimp only [rMktL0, mData]; omega,
    by rw [hFinRMS, u64_sub_toNat_noWrap hRedSLeM]; dsimp only [rMktS0, mData]; omega,
    hOiL'Le, hOiS'Le⟩

/-- **P8 Constructive Outage-Exit Opcode Bundle (`p8_all_outage_exit_ops_constructive`)**:
    Closes Audit Gap 5 by bundling **CONSTRUCTIVE SINGLE-TX `Program.dispatch` SUCCESS** (with exact
    post-state transitions and zero unconstrained assumptions) for ALL 4 outage-exit opcodes:
    1. **Op 14 (`StartWindDown`)**: transitions stale active market → `STATUS_WINDDOWN` at `windDownSlot = s.slot`.
    2. **Op 15 (`ForceClosePair`)**: succeeds on any opposing settled wind-down pair and strictly drops both
       `oiLong` and `oiShort` by `q ≥ 1`.
    3. **Op 16 (`ResolveMarket`)**: transitions zero-OI wind-down market → `STATUS_RESOLVED` with exact
       `resolvedNum = min(rPool, totPnl)` and `resolvedDen = totPnl`.
    4. **Op 17 (`ClaimResolved`)**: clears the resolved flat leg (`active' = 0`, `posPnl' = 0`), decrements
       `pfl.legCount`, and credits the **EXACT** pro-rata payout `payout = if resDen == 0 || posPnl == 0 then 0 else mulDivNat posPnl resNum resDen`
       to `pfl.capital`. -/
theorem p8_all_outage_exit_ops_constructive :
    -- 1. Op 14 StartWindDown constructive `Program.dispatch` success
    (∀ {input : Ptr} {s : SvmState} {mkt caller : AccountView} {n : UInt64} {acc0 : AccountView}
       {ix : LeanSVM.ByteSlice} {progId : Ptr},
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s →
      parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.startWindDown →
      s.readU8 (caller + ABI.accIsSignerOffset) ≠ 0 →
      s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 →
      accOwner s mkt = readPubkey s progId →
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size →
      s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET →
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE →
      40 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat → s.stackSp - 40 ≠ 0 →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
      (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
      s.slot ≥ s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) →
      s.slot - s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) >
        s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness) →
      ∃ s', Program.dispatch input s = .ok () s' ∧
        s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) = s.slot) ∧
    -- 2. Op 15 ForceClosePair constructive `Program.dispatch` success + strict OI drop
    (∀ {input : Ptr} {s : SvmState} {dex mkt pflL pflS : AccountView} {n : UInt64} {acc0 : AccountView}
       {ix : LeanSVM.ByteSlice} {progId : Ptr} {slotL slotS : UInt64},
      parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s →
      parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.forceClosePair →
      320 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflL).toNat →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflS).toNat →
      (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64 →
      (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
      (AccountView.dataPtr pflL).toNat + PflOff.size.toNat < 2 ^ 64 →
      (AccountView.dataPtr pflS).toNat + PflOff.size.toNat < 2 ^ 64 →
      spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
      spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pflL) PflOff.size →
      spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pflS) PflOff.size →
      spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pflL) PflOff.size →
      spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pflS) PflOff.size →
      spansDisjoint (AccountView.dataPtr pflL) PflOff.size (AccountView.dataPtr pflS) PflOff.size →
      s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0 →
      s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 →
      s.readU8 (pflL + ABI.accIsWritableOffset) ≠ 0 →
      s.readU8 (pflS + ABI.accIsWritableOffset) ≠ 0 →
      accKey s pflL ≠ accKey s pflS →
      accOwner s dex = readPubkey s progId → s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size →
      s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX →
      accOwner s mkt = readPubkey s progId → s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size →
      s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET →
      accOwner s pflL = readPubkey s progId → s.readU64 (pflL + ABI.accDataLenOffset) = PflOff.size →
      s.readU32 (AccountView.dataPtr pflL + 0) = MAGIC_PORTFOLIO →
      accOwner s pflS = readPubkey s progId → s.readU64 (pflS + ABI.accDataLenOffset) = PflOff.size →
      s.readU32 (AccountView.dataPtr pflS + 0) = MAGIC_PORTFOLIO →
      accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) →
      accKey s dex = readPubkey s (AccountView.dataPtr pflL + PflOff.dex) →
      accKey s dex = readPubkey s (AccountView.dataPtr pflS + PflOff.dex) →
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow)).toNat < 2 ^ 64 →
      s.slot ≥ s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) +
               s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow) →
      slotL.toNat < 8 → slotS.toNat < 8 →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.marketId) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) →
      (∀ j : Nat, j < slotL.toNat →
        s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) (UInt64.ofNat j) + LegOff.active) = 0 ∨
        s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) (UInt64.ofNat j) + LegOff.marketId) ≠
          s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) →
      accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.market) →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.side) = SIDE_LONG →
      0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat →
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.entryK) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.kLong) →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.marketId) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) →
      (∀ j : Nat, j < slotS.toNat →
        s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) (UInt64.ofNat j) + LegOff.active) = 0 ∨
        s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) (UInt64.ofNat j) + LegOff.marketId) ≠
          s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) →
      accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.market) →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.side) = SIDE_SHORT →
      0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat →
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.entryK) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.kShort) →
      0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat →
      0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat ≤
        (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat ≤
        (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat →
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat ≤
        (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat →
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat ≤
        (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat →
      2 ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.activeLegs)).toNat →
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat +
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat ≤
        (s.readU64 (AccountView.dataPtr mkt + MktOff.totalPosPnl)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
        (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat →
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat +
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat < 2 ^ 64 →
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.lockedMm)).toNat ≤
        (s.readU64 (AccountView.dataPtr pflL + PflOff.totalLockedMm)).toNat →
      (s.readU64 (AccountView.dataPtr pflL + PflOff.capital)).toNat +
        (s.readU64 (AccountView.dataPtr pflL + PflOff.totalLockedMm)).toNat +
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat < 2 ^ 64 →
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.lockedMm)).toNat ≤
        (s.readU64 (AccountView.dataPtr pflS + PflOff.totalLockedMm)).toNat →
      (s.readU64 (AccountView.dataPtr pflS + PflOff.capital)).toNat +
        (s.readU64 (AccountView.dataPtr pflS + PflOff.totalLockedMm)).toNat +
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat < 2 ^ 64 →
      ((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat *
        (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 →
      ((((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat *
        (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
        (s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 →
      ((((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat *
        (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
        (s.readU64 (AccountView.dataPtr mkt + MktOff.imBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 →
      (let lpL := Program.legPtrAt (AccountView.dataPtr pflL) slotL
       let baseMm := if s.readU64 (AccountView.dataPtr pflL + PflOff.totalMm) ≥ s.readU64 (lpL + LegOff.cachedMm)
                     then (s.readU64 (AccountView.dataPtr pflL + PflOff.totalMm) - s.readU64 (lpL + LegOff.cachedMm)).toNat else 0
       baseMm + specMarginUpper (s.readU64 (lpL + LegOff.rawBasis)) (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice))
         (s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)) (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)) < 2 ^ 64) →
      (let lpL := Program.legPtrAt (AccountView.dataPtr pflL) slotL
       let baseIm := if s.readU64 (AccountView.dataPtr pflL + PflOff.totalIm) ≥ s.readU64 (lpL + LegOff.cachedIm)
                     then (s.readU64 (AccountView.dataPtr pflL + PflOff.totalIm) - s.readU64 (lpL + LegOff.cachedIm)).toNat else 0
       baseIm + specMarginUpper (s.readU64 (lpL + LegOff.rawBasis)) (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice))
         (s.readU64 (AccountView.dataPtr mkt + MktOff.imBps)) (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)) < 2 ^ 64) →
      ((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat *
        (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 →
      ((((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat *
        (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
        (s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 →
      ((((s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat *
        (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) *
        (s.readU64 (AccountView.dataPtr mkt + MktOff.imBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 →
      (let lpS := Program.legPtrAt (AccountView.dataPtr pflS) slotS
       let baseMm := if s.readU64 (AccountView.dataPtr pflS + PflOff.totalMm) ≥ s.readU64 (lpS + LegOff.cachedMm)
                     then (s.readU64 (AccountView.dataPtr pflS + PflOff.totalMm) - s.readU64 (lpS + LegOff.cachedMm)).toNat else 0
       baseMm + specMarginUpper (s.readU64 (lpS + LegOff.rawBasis)) (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice))
         (s.readU64 (AccountView.dataPtr mkt + MktOff.mmBps)) (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)) < 2 ^ 64) →
      (let lpS := Program.legPtrAt (AccountView.dataPtr pflS) slotS
       let baseIm := if s.readU64 (AccountView.dataPtr pflS + PflOff.totalIm) ≥ s.readU64 (lpS + LegOff.cachedIm)
                     then (s.readU64 (AccountView.dataPtr pflS + PflOff.totalIm) - s.readU64 (lpS + LegOff.cachedIm)).toNat else 0
       baseIm + specMarginUpper (s.readU64 (lpS + LegOff.rawBasis)) (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice))
         (s.readU64 (AccountView.dataPtr mkt + MktOff.imBps)) (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)) < 2 ^ 64) →
      (STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64) →
      0 < mulDivNat (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat
            (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat
            (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat →
      0 < mulDivNat (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat
            (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat
            (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat →
      let mData := AccountView.dataPtr mkt
      let oiL0 := s.readU64 (mData + MktOff.oiLong); let oiS0 := s.readU64 (mData + MktOff.oiShort)
      ∃ s', Program.dispatch input s = .ok () s' ∧
        ∃ q : UInt64, 0 < q.toNat ∧
          s'.readU64 (mData + MktOff.oiLong) = oiL0 - q ∧
          s'.readU64 (mData + MktOff.oiShort) = oiS0 - q ∧
          (s'.readU64 (mData + MktOff.oiLong)).toNat < oiL0.toNat ∧
          (s'.readU64 (mData + MktOff.oiShort)).toNat < oiS0.toNat) ∧
    -- 3. Op 16 ResolveMarket constructive `Program.dispatch` success
    (∀ {input : Ptr} {s : SvmState} {dex mkt : AccountView} {n : UInt64} {acc0 : AccountView}
       {ix : LeanSVM.ByteSlice} {progId : Ptr},
      parseStrict2 input PErr.aliasedAccounts s = .ok (dex, mkt, ix, progId) s →
      parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.resolveMarket →
      s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0 →
      s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 →
      accOwner s dex = readPubkey s progId → s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size →
      s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX →
      accOwner s mkt = readPubkey s progId → s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size →
      s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET →
      accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) →
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN →
      s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0 →
      s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0 →
      s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong) = 0 →
      s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort) = 0 →
      s.readU64 (AccountView.dataPtr mkt + MktOff.activeLegs) = 0 →
      (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64 →
      (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
      spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
        (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat ≤
        (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat < 2 ^ 64 →
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat < 2 ^ 64 →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat < 2 ^ 64 →
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat < 2 ^ 64 →
      let mData := AccountView.dataPtr mkt
      let rPool := s.readU64 (mData + MktOff.realizedPool); let totPnl := s.readU64 (mData + MktOff.totalPosPnl)
      ∃ s', Program.dispatch input s = .ok () s' ∧
        s'.readU8 (mData + MktOff.status) = STATUS_RESOLVED ∧
        s'.readU64 (mData + MktOff.resolvedNum) = (if rPool < totPnl then rPool else totPnl) ∧
        s'.readU64 (mData + MktOff.resolvedDen) = totPnl) ∧
    -- 4. Op 17 ClaimResolved constructive `Program.dispatch` success + exact payout
    (∀ {input : Ptr} {s : SvmState} {dex mkt pfl : AccountView} {n : UInt64} {acc0 : AccountView}
       {ix : LeanSVM.ByteSlice} {progId : Ptr} {slotIdx : UInt64},
      parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s →
      parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.claimResolved →
      8 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat →
      (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64 →
      (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
      (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
      spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
      spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size →
      spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pfl) PflOff.size →
      s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0 →
      s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 →
      s.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0 →
      accOwner s dex = readPubkey s progId → s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size →
      s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX →
      accOwner s mkt = readPubkey s progId → s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size →
      s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET →
      accOwner s pfl = readPubkey s progId → s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size →
      s.readU32 (AccountView.dataPtr pfl + 0) = MAGIC_PORTFOLIO →
      accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) →
      accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) →
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED →
      slotIdx.toNat < 8 →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.marketId) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) →
      (∀ j : Nat, j < slotIdx.toNat →
        s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.active) = 0 ∨
        s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.marketId) ≠
          s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) →
      accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) = SIDE_FLAT →
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis) = 0 →
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm) = 0 →
      (let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
       let posPnl := s.readU64 (lp + LegOff.posPnl)
       let resNum := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedNum)
       let resDen := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedDen)
       0 < resDen.toNat → mulDivNat posPnl.toNat resNum.toNat resDen.toNat < 2 ^ 64) →
      (let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
       let posPnl := s.readU64 (lp + LegOff.posPnl)
       let resNum := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedNum)
       let resDen := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedDen)
       (if resDen == 0 || posPnl == 0 then 0 else mulDivNat posPnl.toNat resNum.toNat resDen.toNat) ≤
         (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat) →
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat ≤
        (s.readU64 (AccountView.dataPtr mkt + MktOff.totalPosPnl)).toNat →
      (let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
       let posPnl := s.readU64 (lp + LegOff.posPnl)
       let resNum := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedNum)
       let resDen := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedDen)
       (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
         (if resDen == 0 || posPnl == 0 then 0 else mulDivNat posPnl.toNat resNum.toNat resDen.toNat) < 2 ^ 64) →
      (let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
       let posPnl := s.readU64 (lp + LegOff.posPnl)
       let resNum := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedNum)
       let resDen := s.readU64 (AccountView.dataPtr mkt + MktOff.resolvedDen)
       (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
         (if resDen == 0 || posPnl == 0 then 0 else mulDivNat posPnl.toNat resNum.toNat resDen.toNat) < 2 ^ 64) →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
        (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat ≤
        (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat < 2 ^ 64 →
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat < 2 ^ 64 →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat < 2 ^ 64 →
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat < 2 ^ 64 →
      let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
      let lp := Program.legPtrAt fData slotIdx
      let posPnl := s.readU64 (lp + LegOff.posPnl)
      let resNum := s.readU64 (mData + MktOff.resolvedNum)
      let resDen := s.readU64 (mData + MktOff.resolvedDen)
      let cap0 := s.readU64 (fData + PflOff.capital); let cnt0 := s.readU8 (fData + PflOff.legCount)
      let payoutNat := if resDen == 0 || posPnl == 0 then 0 else mulDivNat posPnl.toNat resNum.toNat resDen.toNat
      ∃ s', Program.dispatch input s = .ok () s' ∧
        s'.readU8 (lp + LegOff.active) = 0 ∧
        s'.readU64 (lp + LegOff.posPnl) = 0 ∧
        s'.readU8 (fData + PflOff.legCount) = (if cnt0 > 0 then cnt0 - 1 else 0) ∧
        (s'.readU64 (fData + PflOff.capital)).toNat = cap0.toNat + payoutNat) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ hParse hIx hIxLen hOp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    obtain ⟨s', hOk, hSt, hWd⟩ := op14_startWindDown_succeeds hParse h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    exact ⟨s', by rw [(dispatch_eq_of_op hIx hIxLen).1 hOp]; exact hOk, hSt, hWd⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hParse hIx hIxLen hOp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
      h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40
      h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64
      h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84
    obtain ⟨s', _, hDisp, q, _, _, hQPos, _, _, _, _, _, _, hOiL, hOiS, _, _, hDropL, hDropS, _, _, _, _⟩ :=
      op15_forceClosePair_succeeds hParse h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
        h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40
        h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64
        h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84
    exact ⟨s', hDisp _ _ hIx hIxLen hOp, q, hQPos, hOiL, hOiS, hDropL, hDropS⟩
  · intro _ _ _ _ _ _ _ _ hParse hIx hIxLen hOp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      h16 h17 h18 h19 h20 h21 h22 h23 h24
    obtain ⟨s', hOk, hSt, hRN, hRD⟩ := op16_resolveMarket_succeeds hParse h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    exact ⟨s', by rw [(dispatch_eq_of_op hIx hIxLen).2.2.1 hOp]; exact hOk, hSt, hRN, hRD⟩
  · intro _ _ _ _ _ _ _ _ _ _ hParse hIx hIxLen hOp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39
      h40 h41 h42 h43 h44 h45
    obtain ⟨s', _, hDisp, hAct, hPnl, hCnt, hCap, _, _⟩ :=
      op17_claimResolved_succeeds hParse h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39
        h40 h41 h42 h43 h44 h45
    exact ⟨s', hDisp _ _ hIx hIxLen hOp, hAct, hPnl, hCnt, hCap⟩

/-- **THEOREM P8 (`can_always_exit_stale_market_bounded` — Real Chained `Program.dispatch` Trace)**:
    Composes the 5 actual compiled `Program.dispatch` stages:
      - Stage 1 (`Op 14 StartWindDown`, 1 tx, proved constructive in `op14_startWindDown_succeeds`),
      - Stage 2 (`k ≤ oi₀` × `Op 15 ForceClosePair` txs, strict OI drop proved in `op15_forceClosePair_strict_progress`),
      - Stage 3 (`Op 16 ResolveMarket`, 1 tx, proved constructive in `op16_resolveMarket_succeeds`),
      - Stage 4 (`Op 17 ClaimResolved`, 1 tx, crediting exact pro-rata payout to `pfl.capital`),
      - Stage 5 (`Op 7 WithdrawCollateral`, 1 tx, proved constructive in `op7_withdraw_succeeds_active` / `p7_chain_withdraw_tx_exists`),
    into a SINGLE genuine `DispatchTrace s₀ s₅ (k + 4)` with `k + 4 ≤ oi₀ + 4` executing
    ACTUAL compiled `Percolator.Program.dispatch` at EVERY step! -/
theorem can_always_exit_stale_market_bounded
    {s₀ s₁ s₂ s₃ s₄ s₅ : SvmState} {oi₀ k : Nat}
    {in14 in16 in17 in7 : Ptr}
    (hOp14 : Program.dispatch in14 s₀ = .ok () s₁)
    (hOp15 : DispatchTrace s₁ s₂ k ∧ k ≤ oi₀)
    (hOp16 : Program.dispatch in16 s₂ = .ok () s₃)
    (hOp17 : Program.dispatch in17 s₃ = .ok () s₄)
    (hOp7  : Program.dispatch in7  s₄ = .ok () s₅) :
    ∃ totalTxs : Nat, totalTxs ≤ oi₀ + 4 ∧ DispatchTrace s₀ s₅ totalTxs := by
  refine ⟨k + 4, by omega, ?_⟩
  have tAll := ((((DispatchTrace.singleTx in14 hOp14).trans hOp15.1).trans
    (DispatchTrace.singleTx in16 hOp16)).trans (DispatchTrace.singleTx in17 hOp17)).trans
    (DispatchTrace.singleTx in7 hOp7)
  have hEq : 1 + k + 1 + 1 + 1 = k + 4 := by omega
  rw [hEq] at tAll; exact tAll

/-! ===========================================================================
    SECTION 5B: S10 NON-EXACT ADL BOUNDED WIND-DOWN TERMINATION
                (`ClearDeadLeg` vs `ForceClosePair` + `p8_winddown_progress_liveness_bounded_steps`)
    =========================================================================== -/

private theorem dispatch_clearDeadLeg_eq {input : Ptr} {s : SvmState}
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hIx : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hLen : ix.len ≥ 1)
    (hOp : s.readU8 ix.ptr = IxOp.clearDeadLeg) :
    Program.dispatch input s = Program.handleClearDeadLeg input s := by
  unfold Program.dispatch
  dsimp only [Bind.bind, SolanaM.bind]
  rw [hIx]; dsimp only
  have hReq : SolanaM.require (ix.len >= 1) Err.invalidInstructionData s = .ok () s := by
    unfold SolanaM.require; simp [hLen]; rfl
  rw [hReq]; dsimp only
  have hLd : loadU8 ix.ptr 0 s = .ok IxOp.clearDeadLeg s := by
    unfold loadU8 rawLoadU8; rw [u64_add_0, hOp]
  rw [hLd]; rfl

/-- **S10 Sole-Leg Cap Identity (`s10_sole_leg_cap_eq_oi`)**:
    When a single active leg holds all remaining raw basis on its side (`rLeg = rSide`),
    its wind-down close cap equals `oi` (`> 0`) even under non-exact ADL rounding. -/
theorem s10_sole_leg_cap_eq_oi (oi rSide : Nat)
    (hOiPos : 0 < oi) (_hOiLe : oi ≤ rSide) :
    min oi ((rSide * oi) / rSide) = oi ∧ 0 < min oi ((rSide * oi) / rSide) := by
  have hRPos : 0 < rSide := by omega
  have h : (rSide * oi) / rSide = oi := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel oi hRPos
  have h1 : min oi ((rSide * oi) / rSide) = oi := by
    rw [h]
    exact Nat.min_self oi
  exact ⟨h1, by rw [h1]; exact hOiPos⟩

/-- **S10 Zero-Cap Safety Lemma (`s10_capZero_implies_oi_le_sub_raw`)**:
    Whenever a live leg (`rawB > 0`, `rawB ≤ rSide`) on an active-OI side (`oi > 0`)
    has `cap = ⌊rawB * oi / rSide⌋ = 0`, removing `rawB` strictly reduces `rSide`
    while preserving `oi ≤ rSide - rawB`! -/
theorem s10_capZero_implies_oi_le_sub_raw (rawB oi rSide : Nat)
    (hRawPos : 0 < rawB) (hOiPos : 0 < oi) (hRawLe : rawB ≤ rSide)
    (hCap0 : (rawB * oi) / rSide = 0) :
    oi ≤ rSide - rawB := by
  have hRPos : 0 < rSide := by omega
  have hLt : rawB * oi < rSide := (Nat.div_eq_zero_iff.mp hCap0).resolve_left (Nat.ne_of_gt hRPos)
  let a := rawB - 1
  let b := oi - 1
  have ha : rawB = a + 1 := by omega
  have hb : oi = b + 1 := by omega
  have hMul : rawB * oi = a * b + a + b + 1 := by
    rw [ha, hb, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    simp; omega
  omega

/-- **S10 Bounded Wind-Down Termination (`p8_winddown_progress_liveness_bounded_steps`)**:
    Directly via `LeanSVM.Verify.liveness_bounded_steps`: any wind-down transition relation
    that strictly lowers `rawSum = rawBasisLong + rawBasisShort` whenever `0 < rawSum s`
    reaches `rawSum sN = 0` in at most `rawSum s0` steps. -/
theorem p8_winddown_progress_liveness_bounded_steps {S : Type}
    (rawSum : S → Nat) (Step : S → S → Prop)
    (hProg : ∀ s, 0 < rawSum s → ∃ s', Step s s' ∧ rawSum s' < rawSum s)
    (s0 : S) :
    ∃ sN, ReachWithin Step (rawSum s0) s0 sN ∧ rawSum sN = 0 := by
  exact
    (liveness_bounded_steps Step (fun _ => True) (fun s => rawSum s = 0) rawSum
      (fun x _ hNotGoal =>
        let ⟨s', hs, hlt⟩ := hProg x (Nat.pos_of_ne_zero (fun h => hNotGoal (by rw [h])))
        ⟨s', hs, trivial, hlt⟩)
      s0 trivial).elim fun sN h => ⟨sN, h.1, h.2.2⟩

private theorem op13_clearDeadLeg_tail_succeeds
    {mData fData slotIdx curSlot rawB : UInt64} {sideU : UInt8} {sSet : SvmState}
    (hSpLo : 56 ≤ sSet.stackSp.toNat) (hSpHi : sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMHi : STACK_MEM_HI.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hFHi : STACK_MEM_HI.toNat ≤ fData.toNat) (hFNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSlot : slotIdx.toNat < 8)
    (_hWD : sSet.readU8 (mData + MktOff.status) = STATUS_WINDDOWN)
    (_hSideNe : sideU ≠ SIDE_FLAT)
    (hRawPos : 0 < rawB.toNat)
    (hActGe1 : 1 ≤ (sSet.readU64 (mData + MktOff.activeLegs)).toNat)
    (_hAdlLLe : (sSet.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe : (sSet.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hSyncB : LegSyncBounds mData fData slotIdx rawB sSet)
    (hRawLeSide : rawB.toNat ≤ (sSet.readU64 (mData + if sideU == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat)
    (hOiLeSide : (sSet.readU64 (mData + if sideU == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)).toNat ≤
                   (sSet.readU64 (mData + if sideU == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat)
    (hCap0 : (sSet.readU64 (mData + if sideU == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)).toNat = 0 ∨
             mulDivNat rawB.toNat
               (sSet.readU64 (mData + if sideU == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)).toNat
               (sSet.readU64 (mData + if sideU == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat = 0) :
    let oiOff := if sideU == SIDE_LONG then MktOff.oiLong else MktOff.oiShort
    let rOff := if sideU == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort
    let otherOiOff := if sideU == SIDE_LONG then MktOff.oiShort else MktOff.oiLong
    let otherROff := if sideU == SIDE_LONG then MktOff.rawBasisShort else MktOff.rawBasisLong
    let oiSide0 := sSet.readU64 (mData + oiOff)
    let rSide0 := sSet.readU64 (mData + rOff)
    ∃ sFin,
      (do
        if sideU == SIDE_LONG then
          let oiL ← loadU64 mData MktOff.oiLong
          let rL  ← loadU64 mData MktOff.rawBasisLong
          let rL' ← checkedSub64 rL rawB
          let capL ←
            if oiL == 0 || rL == 0 then pure 0
            else if oiL == rL then pure (if rawB < oiL then rawB else oiL)
            else Math.mulDiv64 rawB oiL rL
          SolanaM.require (oiL == 0 || (STATUS_WINDDOWN == STATUS_WINDDOWN && capL == 0 && oiL <= rL')) PErr.nonzeroOi
          storeU64 mData MktOff.rawBasisLong rL'
          storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL rL')
        else
          let oiS ← loadU64 mData MktOff.oiShort
          let rS  ← loadU64 mData MktOff.rawBasisShort
          let rS' ← checkedSub64 rS rawB
          let capS ←
            if oiS == 0 || rS == 0 then pure 0
            else if oiS == rS then pure (if rawB < oiS then rawB else oiS)
            else Math.mulDiv64 rawB oiS rS
          SolanaM.require (oiS == 0 || (STATUS_WINDDOWN == STATUS_WINDDOWN && capS == 0 && oiS <= rS')) PErr.nonzeroOi
          storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS rS')
        storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT
        storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis 0
        Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData slotIdx curSlot
        Program.freeLegIfEmpty fData slotIdx
        if (← loadU64 mData MktOff.rawBasisLong) == 0 && (← loadU64 mData MktOff.rawBasisShort) == 0 &&
           (← loadU64 mData MktOff.totalPosPnl) == 0 then
          storeU8 mData MktOff.deficitMode 0) sSet = .ok () sFin ∧
      sFin.readU64 (mData + rOff) = rSide0 - rawB ∧
      (sFin.readU64 (mData + rOff)).toNat < rSide0.toNat ∧
      sFin.readU64 (mData + oiOff) = oiSide0 ∧
      (sFin.readU64 (mData + oiOff)).toNat ≤ (sFin.readU64 (mData + rOff)).toNat ∧
      sFin.readU64 (mData + otherOiOff) = sSet.readU64 (mData + otherOiOff) ∧
      sFin.readU64 (mData + otherROff) = sSet.readU64 (mData + otherROff) := by
  intro oiOff rOff otherOiOff otherROff oiSide0 rSide0
  let adlOff := if sideU == SIDE_LONG then MktOff.adlLong else MktOff.adlShort
  let lp := Program.legPtrAt fData slotIdx
  have hMSz : MktOff.size.toNat = 400 := rfl; have hFSz : PflOff.size.toNat = 976 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSideOff1 : LegOff.side.toNat = 1 := rfl
  have hRawOff48 : LegOff.rawBasis.toNat = 48 := rfl
  have hActOff288 : MktOff.activeLegs.toNat = 288 := rfl
  have hDefOff5 : MktOff.deficitMode.toNat = 5 := rfl
  have hMNW400 : mData.toNat + 400 < 2 ^ 64 := by rw [← hMSz]; exact hMNW
  have hFNW976 : fData.toNat + 976 < 2 ^ 64 := by rw [← hFSz]; exact hFNW
  have hDisjMF' : mData.toNat + 400 ≤ fData.toNat ∨ fData.toNat + 976 ≤ mData.toNat := by
    rcases hDisjMF with hd | hd
    · exact Or.inl (by rw [← hMSz]; exact hd)
    · exact Or.inr (by rw [← hFSz]; exact hd)
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_u64_eq fData slotIdx hFNW hSlot
  have hRawLeSide' : rawB.toNat ≤ rSide0.toNat := hRawLeSide
  have hOiLeSide' : oiSide0.toNat ≤ rSide0.toNat := hOiLeSide
  have hCap0' : oiSide0.toNat = 0 ∨ mulDivNat rawB.toNat oiSide0.toNat rSide0.toNat = 0 := hCap0
  let rSide' := rSide0 - rawB
  have hR'Nat : rSide'.toNat = rSide0.toNat - rawB.toNat := u64_sub_toNat_noWrap hRawLeSide'
  have hR'Lt : rSide'.toNat < rSide0.toNat := by omega
  have hOiLeR' : oiSide0.toNat ≤ rSide'.toNat := by
    rcases hCap0' with h0 | hCapZ
    · omega
    · by_cases hOi0 : oiSide0.toNat = 0
      · omega
      · have hOiPos : 0 < oiSide0.toNat := by omega
        have hCapZ' : (rawB.toNat * oiSide0.toNat) / rSide0.toNat = 0 := hCapZ
        have := s10_capZero_implies_oi_le_sub_raw rawB.toNat oiSide0.toNat rSide0.toNat hRawPos hOiPos hRawLeSide' hCapZ'
        omega
  have hCapStep : ∃ cap sC,
      (∀ {β : Type} (cont : UInt64 → SolanaM β) (r : β) (sEnd : SvmState),
        cont cap sC = .ok r sEnd →
        (if oiSide0 == 0 || rSide0 == 0 then do let c ← pure (0 : UInt64); cont c
         else if oiSide0 == rSide0 then do let c ← pure (if rawB < oiSide0 then rawB else oiSide0); cont c
         else do let c ← Math.mulDiv64 rawB oiSide0 rSide0; cont c) sSet = .ok r sEnd) ∧
      (oiSide0 == 0 || (STATUS_WINDDOWN == STATUS_WINDDOWN && cap == 0 && oiSide0 <= rSide')) = true ∧
      sSet.stackSp.toNat - 8 ≤ sC.stackSp.toNat ∧ sC.stackSp.toNat ≤ sSet.stackSp.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sC.mem x = sSet.mem x) := by
    by_cases hOi0 : (oiSide0 == 0) = true
    · refine ⟨0, sSet, fun _ _ _ hc => by simp [hOi0]; exact step_ok rfl hc,
        by simp [hOi0], by omega, Nat.le_refl _, fun _ _ => rfl⟩
    · have hOi0F : (oiSide0 == 0) = false := Bool.eq_false_iff.mpr hOi0
      have hOiPos : 0 < oiSide0.toNat := Nat.pos_of_ne_zero fun hz => hOi0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp hz))
      have hRPos : 0 < rSide0.toNat := by omega
      have hRNe0 : rSide0 ≠ 0 := fun h => by rw [h] at hRPos; exact Nat.lt_irrefl 0 hRPos
      have hR0F : (rSide0 == 0) = false := beq_eq_false_iff_ne.mpr hRNe0
      have hCapZ : mulDivNat rawB.toNat oiSide0.toNat rSide0.toNat = 0 := by
        rcases hCap0' with h0 | hZ
        · omega
        · exact hZ
      have hNeEq : (oiSide0 == rSide0) = false := beq_eq_false_iff_ne.mpr fun hEq => by
        have hEqN : oiSide0.toNat = rSide0.toNat := congrArg UInt64.toNat hEq
        unfold mulDivNat at hCapZ
        rw [hEqN, Nat.mul_div_cancel _ hRPos] at hCapZ
        omega
      have hMdLe : rawB.toNat * oiSide0.toNat / rSide0.toNat ≤ rawB.toNat :=
        MathSpecs.floorMulDiv_le_left rawB.toNat oiSide0.toNat rSide0.toNat hOiLeSide'
      have hNoOv : rawB.toNat * oiSide0.toNat / rSide0.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hMdLe rawB.toNat_lt
      obtain ⟨cap, sC, hMd, hCapNat, hSpC, hMemC⟩ := Math.mulDiv64_succeeds rawB oiSide0 rSide0 sSet hRNe0 hNoOv (by omega)
      have hCapEq0 : cap = 0 := UInt64.toNat_inj.mp (by rw [hCapNat]; exact hCapZ)
      have hSpCB : sSet.stackSp.toNat - 8 ≤ sC.stackSp.toNat ∧ sC.stackSp.toNat ≤ sSet.stackSp.toNat := by
        rcases hSpC with he | he
        · rw [he]; omega
        · rw [he, u64_sub_toNat_noWrap (by omega), h8]; omega
      have hLeR' : decide (oiSide0 ≤ rSide') = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr hOiLeR')
      refine ⟨cap, sC,
        fun _ _ _ hc => by simp only [hOi0F, hR0F, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hNeEq]; exact step_ok hMd hc,
        by simp [hCapEq0, hLeR'], hSpCB.1, hSpCB.2,
        fun x hx => hMemC x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩
  obtain ⟨cap, sC, hCapOk, hCapReq, hSpCLo, hSpCHi, hCMem⟩ := hCapStep
  let sW1 := sC.writeU64 (mData + rOff) rSide'
  have hW1Sp : sW1.stackSp = sC.stackSp := rfl
  obtain ⟨adl', sAd, hAdOk, hAdLe, hSpAdLo, hSpAdHi, hAdMem⟩ :=
    deriveAdlU64_succeeds oiSide0 rSide' sW1 (by rw [hW1Sp]; omega) (by rw [hW1Sp]; omega)
  have hAdSpLo' : sSet.stackSp.toNat - 16 ≤ sAd.stackSp.toNat := by rw [hW1Sp] at hSpAdLo; omega
  have hAdSpHi' : sAd.stackSp.toNat ≤ sSet.stackSp.toNat := by rw [hW1Sp] at hSpAdHi; omega
  let sM1 := sAd.writeU64 (mData + adlOff) adl'
  let sM2 := sM1.writeU8 (lp + LegOff.side) SIDE_FLAT
  let sM3 := sM2.writeU64 (lp + LegOff.rawBasis) 0
  let sM4 := sM3.writeU64 (mData + MktOff.activeLegs) (sM3.readU64 (mData + MktOff.activeLegs) - 1)
  have hROffBounds : 224 ≤ rOff.toNat ∧ rOff.toNat + 8 ≤ 240 := by
    dsimp only [rOff]; split <;> decide
  have hAdlOffBounds : 240 ≤ adlOff.toNat ∧ adlOff.toNat + 8 ≤ 256 := by
    dsimp only [adlOff]; split <;> decide
  have hOiOffBounds : 208 ≤ oiOff.toNat ∧ oiOff.toNat + 8 ≤ 224 := by
    dsimp only [oiOff]; split <;> decide
  have hOtherOiBounds : 208 ≤ otherOiOff.toNat ∧ otherOiOff.toNat + 8 ≤ 224 := by
    dsimp only [otherOiOff]; split <;> decide
  have hOtherRBounds : 224 ≤ otherROff.toNat ∧ otherROff.toNat + 8 ≤ 240 := by
    dsimp only [otherROff]; split <;> decide
  have hMRNW : (mData + rOff).toNat = mData.toNat + rOff.toNat := u64_add_toNat_noWrap (by omega)
  have hMANW : (mData + adlOff).toNat = mData.toNat + adlOff.toNat := u64_add_toNat_noWrap (by omega)
  have hMActNW : (mData + MktOff.activeLegs).toNat = mData.toNat + 288 := by
    rw [u64_add_toNat_noWrap (by omega), hActOff288]
  have hLpSideNW : (lp + LegOff.side).toNat = lp.toNat + 1 := by
    rw [u64_add_toNat_noWrap (by omega), hSideOff1]
  have hLpRawNW : (lp + LegOff.rawBasis).toNat = lp.toNat + 48 := by
    rw [u64_add_toNat_noWrap (by omega), hRawOff48]
  have hPostAdEq : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (mData + rOff) 8 x → ¬ inSpan (mData + adlOff) 8 x →
      ¬ inSpan fData PflOff.size x → ¬ inSpan (mData + MktOff.activeLegs) 8 x →
      sM4.mem x = sSet.mem x := fun x hx hnr hna hnf hnact => by
    have h1 := mem_writeU64_outside_span sM3 (mData + MktOff.activeLegs) x (sM3.readU64 (mData + MktOff.activeLegs) - 1)
      (by omega) hnact
    have h2 := mem_writeU64_outside_span sM2 (lp + LegOff.rawBasis) x 0
      (by omega) (fun hin => hnf ⟨by have := hin.1; omega, by have := hin.2; rw [hFSz]; omega⟩)
    have h3 := mem_writeU8_ne sM1 (lp + LegOff.side) x SIDE_FLAT
      (fun heq => hnf ⟨by rw [heq]; omega, by rw [heq, hFSz]; omega⟩)
    have h4 := mem_writeU64_outside_span sAd (mData + adlOff) x adl' (by omega) hna
    have h5 := hAdMem x (by omega)
    have h6 := mem_writeU64_outside_span sC (mData + rOff) x rSide' (by omega) hnr
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (hCMem x hx))))))
  have hM4Mkt : ∀ o : UInt64, o.toNat + 8 ≤ 400 →
      (o.toNat + 8 ≤ 224 ∨ (240 ≤ o.toNat ∧ o.toNat + 8 ≤ 240) ∨ (256 ≤ o.toNat ∧ o.toNat + 8 ≤ 288) ∨ 296 ≤ o.toNat) →
      sM4.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o ho hsep => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPostAdEq x (by have := hx.1; omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rw [hFSz] at *; rcases hDisjMF' with hd | hd <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
  have hM4DisjMkt : ∀ o : UInt64, o.toNat + 8 ≤ 400 →
      (o.toNat + 8 ≤ rOff.toNat ∨ rOff.toNat + 8 ≤ o.toNat) →
      (o.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ o.toNat) →
      (o.toNat + 8 ≤ 288 ∨ 296 ≤ o.toNat) →
      sM4.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o ho h1 h2 h3 => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPostAdEq x (by have := hx.1; omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases h1 with d | d <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases h2 with d | d <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rw [hFSz] at *; rcases hDisjMF' with hd | hd <;> omega)
        (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases h3 with d | d <;> omega)
  have hM4RSide : sM4.readU64 (mData + rOff) = rSide' := by
    have hM3EqAd : sM3.readU64 (mData + rOff) = sAd.readU64 (mData + rOff) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        (mem_writeU64_outside_span sM2 (lp + LegOff.rawBasis) x 0 (by omega)
          (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF' with hd | hd <;> omega)).trans
        ((mem_writeU8_ne sM1 (lp + LegOff.side) x SIDE_FLAT
          (fun heq => by have := hx.1; have := hx.2; rw [heq] at *; rcases hDisjMF' with hd | hd <;> omega)).trans
        (mem_writeU64_outside_span sAd (mData + adlOff) x adl' (by omega)
          (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega)))
    have hM4EqM3 : sM4.readU64 (mData + rOff) = sM3.readU64 (mData + rOff) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        mem_writeU64_outside_span sM3 (mData + MktOff.activeLegs) x (sM3.readU64 (mData + MktOff.activeLegs) - 1) (by omega)
          (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega)
    have hAdEqW1 : sAd.readU64 (mData + rOff) = sW1.readU64 (mData + rOff) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => hAdMem x (by have := hx.1; omega)
    rw [hM4EqM3, hM3EqAd, hAdEqW1]; exact SvmState.readU64_writeU64_same _ _ _
  have hM4Adl : sM4.readU64 (mData + adlOff) = adl' := by
    exact (readU64_eq_of_memEqRange (by omega) fun x hx =>
      (mem_writeU64_outside_span sM3 (mData + MktOff.activeLegs) x (sM3.readU64 (mData + MktOff.activeLegs) - 1) (by omega)
        (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega)).trans
      ((mem_writeU64_outside_span sM2 (lp + LegOff.rawBasis) x 0 (by omega)
        (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF' with hd | hd <;> omega)).trans
      (mem_writeU8_ne sM1 (lp + LegOff.side) x SIDE_FLAT
        (fun heq => by have := hx.1; have := hx.2; rw [heq] at *; rcases hDisjMF' with hd | hd <;> omega)))).trans
      (SvmState.readU64_writeU64_same _ _ _)
  have hM3Act : sM3.readU64 (mData + MktOff.activeLegs) = sSet.readU64 (mData + MktOff.activeLegs) := by
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      (mem_writeU64_outside_span sM2 (lp + LegOff.rawBasis) x 0 (by omega)
        (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF' with hd | hd <;> omega)).trans
      ((mem_writeU8_ne sM1 (lp + LegOff.side) x SIDE_FLAT
        (fun heq => by have := hx.1; have := hx.2; rw [heq] at *; rcases hDisjMF' with hd | hd <;> omega)).trans
      ((mem_writeU64_outside_span sAd (mData + adlOff) x adl' (by omega)
        (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega)).trans
      ((hAdMem x (by have := hx.1; omega)).trans
      ((mem_writeU64_outside_span sC (mData + rOff) x rSide' (by omega)
        (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; omega)).trans
      (hCMem x (by have := hx.1; omega))))))
  have hM4Pfl : ∀ (b o : UInt64), fData.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ fData.toNat + 976 →
      (b.toNat + o.toNat + 8 ≤ lp.toNat ∨ lp.toNat + 56 ≤ b.toNat + o.toNat) →
      sM4.readU64 (b + o) = sSet.readU64 (b + o) := fun b o hlo hhi hsep => by
    have := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      (mem_writeU64_outside_span sM3 (mData + MktOff.activeLegs) x (sM3.readU64 (mData + MktOff.activeLegs) - 1) (by omega)
        (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF' with hd | hd <;> omega)).trans
      ((mem_writeU64_outside_span sM2 (lp + LegOff.rawBasis) x 0 (by omega)
        (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hsep with d | d <;> omega)).trans
      ((mem_writeU8_ne sM1 (lp + LegOff.side) x SIDE_FLAT
        (fun heq => by have := hx.1; have := hx.2; rw [heq] at *; rcases hsep with d | d <;> omega)).trans
      ((mem_writeU64_outside_span sAd (mData + adlOff) x adl' (by omega)
        (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF' with hd | hd <;> omega)).trans
      ((hAdMem x (by have := hx.1; omega)).trans
      ((mem_writeU64_outside_span sC (mData + rOff) x rSide' (by omega)
        (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF' with hd | hd <;> omega)).trans
      (hCMem x (by have := hx.1; omega)))))))
  have hM4Side : sM4.readU8 (lp + LegOff.side) = SIDE_FLAT := by
    exact (mem_writeU64_outside_span sM3 (mData + MktOff.activeLegs) _ (sM3.readU64 (mData + MktOff.activeLegs) - 1) (by omega)
      (fun hin => by have := hin.1; have := hin.2; rcases hDisjMF' with hd | hd <;> omega)).trans
      ((mem_writeU64_outside_span sM2 (lp + LegOff.rawBasis) _ 0 (by omega)
        (fun hin => by have := hin.1; have := hin.2; omega)).trans
      (mem_writeU8_same sM1 (lp + LegOff.side) SIDE_FLAT))
  have hM4RawB : sM4.readU64 (lp + LegOff.rawBasis) = 0 := by
    exact (readU64_eq_of_memEqRange (by omega) fun x hx =>
      mem_writeU64_outside_span sM3 (mData + MktOff.activeLegs) x (sM3.readU64 (mData + MktOff.activeLegs) - 1) (by omega)
        (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF' with hd | hd <;> omega)).trans
      (SvmState.readU64_writeU64_same sM2 _ _)
  have hM4AdlSync : (sM4.readU64 (mData + if sM4.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ≤ ADL_ONE.toNat := by
    rw [hM4Side, show (SIDE_FLAT == SIDE_LONG) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hSL : (sideU == SIDE_LONG) = true
    · have hDisjAdl : adlOff ≠ MktOff.adlShort := by simp only [adlOff, hSL, ↓reduceIte]; decide
      rw [hM4DisjMkt MktOff.adlShort (by decide) (by dsimp only [rOff]; rw [hSL]; decide)
        (by dsimp only [adlOff]; rw [hSL]; decide) (by decide)]
      exact hAdlSLe
    · have hSLF : (sideU == SIDE_LONG) = false := Bool.eq_false_iff.mpr hSL
      have hEqAdl : adlOff = MktOff.adlShort := by simp only [adlOff, hSLF, Bool.false_eq_true, ↓reduceIte]
      rw [← hEqAdl, hM4Adl]; exact hAdLe
  have hSyncM4 := hSyncB.of_eq (fun o ho hsep => hM4Mkt o ho (by omega))
    (fun o ho => hM4Pfl fData o (Nat.le_refl _) (by omega) (Or.inl (by omega)))
    (fun o h1 h2 => hM4Pfl lp o (by omega) (by omega) (Or.inr (by omega)))
  obtain ⟨sSy, hSyOk, hSpSyLo, hSpSyHi, hSyOut, _, _, _, _, _, _⟩ :=
    syncLegMargins_succeeds (mData := mData) (fData := fData) (slotIdx := slotIdx) (curSlot := curSlot) (rawMax := rawB) (s := sM4)
      (by change 40 ≤ sAd.stackSp.toNat; exact Nat.le_trans (by omega) hAdSpLo')
      (by change sAd.stackSp.toNat ≤ _; exact Nat.le_trans hAdSpHi' hSpHi)
      hMHi hMNW hFHi hFNW hDisjMF hSlot (by rw [hM4RawB]; exact Nat.zero_le _) hM4AdlSync
      hSyncM4.1 hSyncM4.2.1 hSyncM4.2.2.1 hSyncM4.2.2.2.1 hSyncM4.2.2.2.2.1 hSyncM4.2.2.2.2.2.1 hSyncM4.2.2.2.2.2.2
  obtain ⟨sFr, hFrOk, _, hFrOut⟩ := freeLegIfEmpty_total (fData := fData) (slotIdx := slotIdx) (s := sSy) hFNW hSlot
  have hFrMktEq : ∀ o : UInt64, o.toNat + 8 ≤ 400 → sFr.readU64 (mData + o) = sM4.readU64 (mData + o) := fun o ho => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      (hFrOut x fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF with hd | hd <;> omega).trans
      (hSyOut x (by have := hx.1; omega) fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjMF with hd | hd <;> omega)
  let sFin := if (sFr.readU64 (mData + MktOff.rawBasisLong) == 0 &&
                  sFr.readU64 (mData + MktOff.rawBasisShort) == 0 &&
                  sFr.readU64 (mData + MktOff.totalPosPnl) == 0)
              then sFr.writeU8 (mData + MktOff.deficitMode) 0 else sFr
  have hFinMktEq : ∀ o : UInt64, 8 ≤ o.toNat → o.toNat + 8 ≤ 400 → sFin.readU64 (mData + o) = sM4.readU64 (mData + o) := fun o hlo hhi => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    have hD : sFin.readU64 (mData + o) = sFr.readU64 (mData + o) := by
      dsimp only [sFin]; split
      · have : MktOff.deficitMode.toNat = 5 := rfl
        have := u64_add_toNat_noWrap (a := mData) (b := MktOff.deficitMode) (by omega)
        exact readU64_eq_of_memEqRange (by omega) fun x hx =>
          mem_writeU8_ne sFr _ x 0 fun heq => by have := hx.1; rw [heq] at *; omega
      · rfl
    exact hD.trans (hFrMktEq o hhi)
  have hFinRSide : sFin.readU64 (mData + rOff) = rSide0 - rawB :=
    (hFinMktEq rOff (by omega) (by omega)).trans hM4RSide
  have hFinOiSide : sFin.readU64 (mData + oiOff) = oiSide0 :=
    (hFinMktEq oiOff (by omega) (by omega)).trans (hM4Mkt oiOff (by omega) (by omega))
  have hFinOtherOi : sFin.readU64 (mData + otherOiOff) = sSet.readU64 (mData + otherOiOff) :=
    (hFinMktEq otherOiOff (by omega) (by omega)).trans (hM4Mkt otherOiOff (by omega) (by omega))
  have hFinOtherR : sFin.readU64 (mData + otherROff) = sSet.readU64 (mData + otherROff) :=
    (hFinMktEq otherROff (by omega) (by omega)).trans (hM4DisjMkt otherROff (by omega)
      (by dsimp only [otherROff, rOff]; split <;> decide)
      (by dsimp only [otherROff, adlOff]; split <;> decide) (by omega))
  refine ⟨sFin, ?_, hFinRSide, by rw [hFinRSide]; exact hR'Lt, hFinOiSide,
    by rw [hFinOiSide, hFinRSide]; exact hOiLeR', hFinOtherOi, hFinOtherR⟩
  have hSubAct : Program.subU64At mData MktOff.activeLegs 1 sM3 = .ok () sM4 :=
    (prog_subU64At_ok_iff ..).mpr
      ⟨by rw [hM3Act, show (1 : UInt64).toNat = 1 from rfl]; exact hActGe1, rfl⟩
  have hTailCont : (do
      storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis 0
      Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fData slotIdx curSlot
      Program.freeLegIfEmpty fData slotIdx
      if (← loadU64 mData MktOff.rawBasisLong) == 0 && (← loadU64 mData MktOff.rawBasisShort) == 0 &&
         (← loadU64 mData MktOff.totalPosPnl) == 0 then
        storeU8 mData MktOff.deficitMode 0) sM1 = .ok () sFin := by
    refine step_st8 (step_st64 (step_ok hSubAct (step_ok hSyOk (step_ok hFrOk (step_ld64 (step_ld64 (step_ld64 ?_)))))))
    by_cases hD : (sFr.readU64 (mData + MktOff.rawBasisLong) == 0 &&
                   sFr.readU64 (mData + MktOff.rawBasisShort) == 0 &&
                   sFr.readU64 (mData + MktOff.totalPosPnl) == 0) = true
    · simp only [hD, ↓reduceIte]; exact (storeU8_ok_iff ..).mpr (by dsimp only [sFin]; simp only [hD, ↓reduceIte])
    · have hDF : (sFr.readU64 (mData + MktOff.rawBasisLong) == 0 &&
                  sFr.readU64 (mData + MktOff.rawBasisShort) == 0 &&
                  sFr.readU64 (mData + MktOff.totalPosPnl) == 0) = false := Bool.eq_false_iff.mpr hD
      simp only [hDF, Bool.false_eq_true, ↓reduceIte]; dsimp only [sFin]; simp only [hDF, Bool.false_eq_true, ↓reduceIte]; rfl
  by_cases hSL : (sideU == SIDE_LONG) = true
  · simp only [hSL, ↓reduceIte]
    have h1 : oiOff = MktOff.oiLong := by simp only [oiOff, hSL, ↓reduceIte]
    have h2 : rOff = MktOff.rawBasisLong := by simp only [rOff, hSL, ↓reduceIte]
    have h3 : adlOff = MktOff.adlLong := by simp only [adlOff, hSL, ↓reduceIte]
    rw [← h1, ← h2, ← h3]
    refine step_ld64 (step_ld64 (step_ok ((checkedSub64_ok_iff ..).mpr ⟨hRawLeSide', rfl, hR'Nat, rfl⟩)
      (hCapOk _ () sFin (step_req hCapReq (step_st64 (step_ok hAdOk (step_st64 ?_)))))))
    rw [h2]; exact hTailCont
  · have hSLF : (sideU == SIDE_LONG) = false := Bool.eq_false_iff.mpr hSL
    simp only [hSLF, Bool.false_eq_true, ↓reduceIte]
    have h1 : oiOff = MktOff.oiShort := by simp only [oiOff, hSLF, Bool.false_eq_true, ↓reduceIte]
    have h2 : rOff = MktOff.rawBasisShort := by simp only [rOff, hSLF, Bool.false_eq_true, ↓reduceIte]
    have h3 : adlOff = MktOff.adlShort := by simp only [adlOff, hSLF, Bool.false_eq_true, ↓reduceIte]
    rw [← h1, ← h2, ← h3]
    refine step_ld64 (step_ld64 (step_ok ((checkedSub64_ok_iff ..).mpr ⟨hRawLeSide', rfl, hR'Nat, rfl⟩)
      (hCapOk _ () sFin (step_req hCapReq (step_st64 (step_ok hAdOk (step_st64 ?_)))))))
    rw [h2]; exact hTailCont

/-- **S10 Op 13 (`op13_clearDeadLeg_winddown_succeeds` — Constructive on Compiled `Program.handleClearDeadLeg` & `Program.dispatch`)**:
    In `STATUS_WINDDOWN`, whenever an active leg (`0 < rawB ≤ rSide`) on either side (`SIDE_LONG` or `SIDE_SHORT`)
    has `oiSide = 0` OR `cap = ⌊rawB * oiSide / rSide⌋ = 0` (the S10 non-exact ADL dust case),
    executing compiled `Program.handleClearDeadLeg input s` (and `Program.dispatch input s` on `IxOp.clearDeadLeg`)
    **UNCONDITIONALLY SUCCEEDS**, strictly lowers `rawBasisSide` (`rSide' = rSide - rawB < rSide`) while
    preserving `oiSide' = oiSide ≤ rSide'` (and leaving the opposite side's OI and rawBasis unchanged). -/
theorem op13_clearDeadLeg_winddown_succeeds {input : Ptr} {s : SvmState}
    {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {slotIdx : UInt64}
    (hParse   : parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s)
    (hSpLo    : 144 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat)
    (hMktHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hPflHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat)
    (hDNW     : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW     : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hFNW     : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDF  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDisjMF  : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDexWr   : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0)
    (hMktWr   : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hPflWr   : s.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn  : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMag  : s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX)
    (hMktOwn  : accOwner s mkt = readPubkey s progId) (hMktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMktMag  : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hPflOwn  : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMag  : s.readU32 (AccountView.dataPtr pfl + 0) = MAGIC_PORTFOLIO)
    (hMktDex  : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex))
    (hPflDex  : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hWD      : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN)
    (hSlot    : slotIdx.toNat < 8)
    (hAct     : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0)
    (hMid     : s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.marketId) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirst   : ∀ j : Nat, j < slotIdx.toNat →
                  s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.active) = 0 ∨
                  s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) (UInt64.ofNat j) + LegOff.marketId) ≠
                    s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hMktKeyHi : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (hLegMkt  : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market))
    (hSideNe  : s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos  : 0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat)
    (hEntryK  : s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.entryK) =
                  s.readU64 (AccountView.dataPtr mkt +
                    if s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) == SIDE_LONG
                    then MktOff.kLong else MktOff.kShort))
    (hRawLPos : 0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat)
    (hAdlLLe  : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe  : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hActGe1  : 1 ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.activeLegs)).toNat)
    (hPnlLeT  : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.totalPosPnl)).toNat)
    (hResGe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat)
    (hCapLkOv : (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
                (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat < 2 ^ 64)
    (hTCapOv  : (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat < 2 ^ 64)
    (hLockLe  : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat ≤
                  (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hSyncB   : LegSyncBounds (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx
                  (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)) s)
    (hRawLeSide : let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
                  let rOff := if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort
                  (s.readU64 (lp + LegOff.rawBasis)).toNat ≤ (s.readU64 (AccountView.dataPtr mkt + rOff)).toNat)
    (hOiLeSide  : let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
                  let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
                  (s.readU64 (AccountView.dataPtr mkt + if isL then MktOff.oiLong else MktOff.oiShort)).toNat ≤
                    (s.readU64 (AccountView.dataPtr mkt + if isL then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat)
    (hCap0      : let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
                  let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
                  let oiSide := (s.readU64 (AccountView.dataPtr mkt + if isL then MktOff.oiLong else MktOff.oiShort)).toNat
                  let rSide := (s.readU64 (AccountView.dataPtr mkt + if isL then MktOff.rawBasisLong else MktOff.rawBasisShort)).toNat
                  oiSide = 0 ∨ mulDivNat (s.readU64 (lp + LegOff.rawBasis)).toNat oiSide rSide = 0) :
    let mData := AccountView.dataPtr mkt
    let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
    let isL := s.readU8 (lp + LegOff.side) == SIDE_LONG
    let oiOff := if isL then MktOff.oiLong else MktOff.oiShort
    let rOff := if isL then MktOff.rawBasisLong else MktOff.rawBasisShort
    let otherOiOff := if isL then MktOff.oiShort else MktOff.oiLong
    let otherROff := if isL then MktOff.rawBasisShort else MktOff.rawBasisLong
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide0 := s.readU64 (mData + oiOff)
    let rSide0 := s.readU64 (mData + rOff)
    ∃ s', Program.handleClearDeadLeg input s = .ok () s' ∧
      (∀ n acc0, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
        ix.len ≥ 1 → s.readU8 ix.ptr = IxOp.clearDeadLeg → Program.dispatch input s = .ok () s') ∧
      s'.readU64 (mData + rOff) = rSide0 - rawB ∧
      (s'.readU64 (mData + rOff)).toNat < rSide0.toNat ∧
      s'.readU64 (mData + oiOff) = oiSide0 ∧
      (s'.readU64 (mData + oiOff)).toNat ≤ (s'.readU64 (mData + rOff)).toNat ∧
      s'.readU64 (mData + otherOiOff) = s.readU64 (mData + otherOiOff) ∧
      s'.readU64 (mData + otherROff) = s.readU64 (mData + otherROff) := by
  intro mData lp isL oiOff rOff otherOiOff otherROff rawB oiSide0 rSide0
  let dData := AccountView.dataPtr dex; let fData := AccountView.dataPtr pfl
  let sideU := s.readU8 (lp + LegOff.side)
  have hDHi : STACK_MEM_HI.toNat ≤ dData.toNat := hDexHi
  have hMHi : STACK_MEM_HI.toNat ≤ mData.toNat := hMktHi
  have hFHi : STACK_MEM_HI.toNat ≤ fData.toNat := hPflHi
  have hDNW' : dData.toNat + DexOff.size.toNat < 2 ^ 64 := hDNW
  have hMNW' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hMNW
  have hFNW' : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hFNW
  have hDisjDM' : spansDisjoint dData DexOff.size mData MktOff.size := hDisjDM
  have hDisjDF' : spansDisjoint dData DexOff.size fData PflOff.size := hDisjDF
  have hDisjMF' : spansDisjoint mData MktOff.size fData PflOff.size := hDisjMF
  have hDSz : DexOff.size.toNat = 128 := rfl; have hMSz : MktOff.size.toNat = 400 := rfl
  have hFSz : PflOff.size.toNat = 976 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_u64_eq fData slotIdx hFNW' hSlot
  -- Step 1: `getClockSlot` (cost 40):
  obtain ⟨sClk, hClkOk, hClkSp, _, _, _, hClkHi⟩ := program_getClockSlot_succeeds s (by omega) hSpHi
  have hClkSpN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by
    rw [hClkSp]; have : (40 : UInt64).toNat = 40 := rfl; exact u64_sub_toNat_noWrap (by omega)
  have hClkRd64 : ∀ (b o : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat + 8 ≤ 2 ^ 64 →
      sClk.readU64 (b + o) = s.readU64 (b + o) := fun b o hb hnw =>
    readU64_of_eqHi hClkHi (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hClkRd8 : ∀ (b o : UInt64), STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + o.toNat < 2 ^ 64 →
      sClk.readU8 (b + o) = s.readU8 (b + o) := fun b o hb hnw =>
    hClkHi (b + o) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hClkFind : Program.findLegLoop fData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk = .ok slotIdx sClk := by
    rw [hClkRd64 mData MktOff.marketId hMHi (by have : MktOff.marketId.toNat + 8 ≤ 400 := (by decide); omega)]
    exact findLegLoop_succeeds fData _ sClk slotIdx hSlot
      (by rw [hClkRd8 lp LegOff.active (by omega) (by have : LegOff.active.toNat < 104 := (by decide); omega)]; exact hAct)
      (by rw [hClkRd64 lp LegOff.marketId (by omega) (by have : LegOff.marketId.toNat + 8 ≤ 104 := (by decide); omega)]; exact hMid)
      (fun j hj => by
        have hLpJ := legPtrAt_toNat_le fData j (Nat.le_of_lt hFNW') (by omega)
        rw [hClkRd8 _ LegOff.active (by omega) (by have : LegOff.active.toNat < 104 := (by decide); omega),
            hClkRd64 _ LegOff.marketId (by omega) (by have : LegOff.marketId.toNat + 8 ≤ 104 := (by decide); omega)]
        exact hFirst j hj)
  have hClkMkt64 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 → sClk.readU64 (mData + o) = s.readU64 (mData + o) :=
    fun o ho => hClkRd64 mData o hMHi (by omega)
  have hClkDex64 : ∀ (o : UInt64), o.toNat + 8 ≤ 128 → sClk.readU64 (dData + o) = s.readU64 (dData + o) :=
    fun o ho => hClkRd64 dData o hDHi (by omega)
  have hClkF64 : ∀ (o : UInt64), o.toNat + 8 ≤ 976 → sClk.readU64 (fData + o) = s.readU64 (fData + o) :=
    fun o ho => hClkRd64 fData o hFHi (by omega)
  have hClkLp64 : ∀ (o : UInt64), o.toNat + 8 ≤ 104 → sClk.readU64 (lp + o) = s.readU64 (lp + o) :=
    fun o ho => hClkRd64 lp o (by omega) (by omega)
  have hClkSide : sClk.readU8 (lp + LegOff.side) = sideU :=
    hClkRd8 lp LegOff.side (by omega) (by have : LegOff.side.toNat < 104 := (by decide); omega)
  have hClkRawB : sClk.readU64 (lp + LegOff.rawBasis) = rawB :=
    hClkLp64 LegOff.rawBasis (by decide)
  have hClkWD : sClk.readU8 (mData + MktOff.status) = STATUS_WINDDOWN :=
    (hClkRd8 mData MktOff.status hMHi (by have : MktOff.status.toNat < 400 := (by decide); omega)).trans hWD
  -- Step 2: `settleAndRefreshLeg` (`allowBankrupt := true` default in `handleClearDeadLeg`, cost 48):
  obtain ⟨_, sSet, hSetOk, hSpSetLo, hSpSetHi, hSetOut, _, _, _, hSetSide, hSetRawB, hSetBMm, hSetBIm, hSetLkLe, hSetCapLk⟩ :=
    settleAndRefreshLeg_windDown_succeeds (dData := dData) (mData := mData) (fData := fData)
      (slotIdx := slotIdx) (curSlot := s.slot) (rawMax := rawB) (allowBankrupt := true) (s := sClk)
      (by omega) (by omega) hDHi hDNW' hMHi hMNW' hFHi hFNW' hDisjDM' hDisjDF' hDisjMF' hSlot
      hClkWD (by rw [hClkMkt64 MktOff.rawBasisLong (by decide)]; exact hRawLPos)
      (by rw [hClkSide]; exact hSideNe) (by rw [hClkRawB]; exact hRawPos) (by rw [hClkRawB]; exact Nat.le_refl _)
      (by rw [hClkSide, hClkLp64 LegOff.entryK (by decide)]; dsimp only [sideU]
          rw [hClkMkt64 _ (by split <;> decide)]; exact hEntryK)
      (by rw [hClkSide, hClkMkt64 _ (by split <;> decide)]; dsimp only [sideU]
          split
          · exact hAdlLLe
          · exact hAdlSLe)
      (by rw [hClkLp64 LegOff.posPnl (by decide), hClkMkt64 MktOff.totalPosPnl (by decide)]; exact hPnlLeT)
      (by rw [hClkMkt64 MktOff.realizedPool (by decide), hClkDex64 DexOff.totalResidual (by decide)]; exact hResGe)
      (by rw [hClkF64 PflOff.capital (by decide), hClkF64 PflOff.totalLockedMm (by decide), hClkLp64 LegOff.posPnl (by decide)]; exact hCapLkOv)
      (by rw [hClkDex64 DexOff.totalCapital (by decide), hClkLp64 LegOff.posPnl (by decide)]; exact hTCapOv)
      (by rw [hClkMkt64 MktOff.markPrice (by decide)]; exact hSyncB.1)
      (by rw [hClkMkt64 MktOff.markPrice (by decide), hClkMkt64 MktOff.mmBps (by decide)]; exact hSyncB.2.1)
      (by rw [hClkMkt64 MktOff.markPrice (by decide), hClkMkt64 MktOff.imBps (by decide)]; exact hSyncB.2.2.1)
      (by dsimp only; rw [hClkF64 PflOff.totalMm (by decide), hClkLp64 LegOff.cachedMm (by decide),
            hClkMkt64 MktOff.markPrice (by decide), hClkMkt64 MktOff.mmBps (by decide), hClkMkt64 MktOff.minMm (by decide)]; exact hSyncB.2.2.2.1)
      (by dsimp only; rw [hClkF64 PflOff.totalIm (by decide), hClkLp64 LegOff.cachedIm (by decide),
            hClkMkt64 MktOff.markPrice (by decide), hClkMkt64 MktOff.imBps (by decide), hClkMkt64 MktOff.minMm (by decide)]; exact hSyncB.2.2.2.2.1)
      (by rw [hClkLp64 LegOff.lockedMm (by decide), hClkF64 PflOff.totalLockedMm (by decide)]; exact hLockLe)
  have hSetMkt64 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 → (o.toNat + 8 ≤ 176 ∨ (184 ≤ o.toNat ∧ o.toNat + 8 ≤ 192) ∨ 200 ≤ o.toNat) →
      sSet.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho hsep => by
    have := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
    have : MktOff.realizedPool.toNat = 176 := rfl; have : MktOff.totalPosPnl.toNat = 192 := rfl
    have : DexOff.totalResidual.toNat = 112 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.realizedPool) (by omega)
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.totalPosPnl) (by omega)
    have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalResidual) (by omega)
    have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalCapital) (by omega)
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => hSetOut x (by have := hx.1; omega)
      (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
      (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; omega)
      (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjDM' with hd | hd <;> omega)
      (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjDM' with hd | hd <;> omega)
      (fun h => by have := hx.1; have := hx.2; have := h.1; have := h.2; rcases hDisjMF' with hd | hd <;> omega)).trans (hClkMkt64 o ho)
  have hSetWD : sSet.readU8 (mData + MktOff.status) = STATUS_WINDDOWN := by
    have : MktOff.status.toNat = 4 := rfl
    have : MktOff.realizedPool.toNat = 176 := rfl; have : MktOff.totalPosPnl.toNat = 192 := rfl
    have : DexOff.totalResidual.toNat = 112 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.status) (by omega)
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.realizedPool) (by omega)
    have := u64_add_toNat_noWrap (a := mData) (b := MktOff.totalPosPnl) (by omega)
    have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalResidual) (by omega)
    have := u64_add_toNat_noWrap (a := dData) (b := DexOff.totalCapital) (by omega)
    exact (hSetOut _ (by omega)
      (fun h => by have := h.1; have := h.2; omega)
      (fun h => by have := h.1; have := h.2; omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjDM' with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjDM' with hd | hd <;> omega)
      (fun h => by have := h.1; have := h.2; rcases hDisjMF' with hd | hd <;> omega)).trans hClkWD
  have hSetSyncB : LegSyncBounds mData fData slotIdx rawB sSet :=
    ⟨by rw [hSetMkt64 MktOff.markPrice (by decide) (by decide)]; exact hSyncB.1,
     by rw [hSetMkt64 MktOff.markPrice (by decide) (by decide), hSetMkt64 MktOff.mmBps (by decide) (by decide)]; exact hSyncB.2.1,
     by rw [hSetMkt64 MktOff.markPrice (by decide) (by decide), hSetMkt64 MktOff.imBps (by decide) (by decide)]; exact hSyncB.2.2.1,
     by rw [hSetBMm, hClkF64 PflOff.totalMm (by decide), hClkLp64 LegOff.cachedMm (by decide),
          hSetMkt64 MktOff.markPrice (by decide) (by decide), hSetMkt64 MktOff.mmBps (by decide) (by decide),
          hSetMkt64 MktOff.minMm (by decide) (by decide)]; exact hSyncB.2.2.2.1,
     by rw [hSetBIm, hClkF64 PflOff.totalIm (by decide), hClkLp64 LegOff.cachedIm (by decide),
          hSetMkt64 MktOff.markPrice (by decide) (by decide), hSetMkt64 MktOff.imBps (by decide) (by decide),
          hSetMkt64 MktOff.minMm (by decide) (by decide)]; exact hSyncB.2.2.2.2.1,
     hSetLkLe, hSetCapLk⟩
  obtain ⟨sFin, hTailOk, hFinRSide, hFinRLt, hFinOiSide, hFinOiLe, hFinOtherOi, hFinOtherR⟩ :=
    op13_clearDeadLeg_tail_succeeds (mData := mData) (fData := fData) (slotIdx := slotIdx)
      (curSlot := s.slot) (rawB := rawB) (sideU := sideU) (sSet := sSet)
      (by omega) (by omega) hMHi hMNW' hFHi hFNW' hDisjMF' hSlot hSetWD hSideNe hRawPos
      (by rw [hSetMkt64 MktOff.activeLegs (by decide) (by decide)]; exact hActGe1)
      (by rw [hSetMkt64 MktOff.adlLong (by decide) (by decide)]; exact hAdlLLe)
      (by rw [hSetMkt64 MktOff.adlShort (by decide) (by decide)]; exact hAdlSLe)
      hSetSyncB
      (by rw [hSetMkt64 _ (by split <;> decide) (by split <;> decide)]; exact hRawLeSide)
      (by rw [hSetMkt64 _ (by split <;> decide) (by split <;> decide),
              hSetMkt64 _ (by split <;> decide) (by split <;> decide)]; exact hOiLeSide)
      (by rw [hSetMkt64 _ (by split <;> decide) (by split <;> decide),
              hSetMkt64 _ (by split <;> decide) (by split <;> decide)]; exact hCap0)
  rw [hSetMkt64 rOff (by dsimp only [rOff]; split <;> decide) (by dsimp only [rOff]; split <;> decide)] at hFinRSide hFinRLt
  rw [hSetMkt64 oiOff (by dsimp only [oiOff]; split <;> decide) (by dsimp only [oiOff]; split <;> decide)] at hFinOiSide
  rw [hSetMkt64 otherOiOff (by dsimp only [otherOiOff]; split <;> decide) (by dsimp only [otherOiOff]; split <;> decide)] at hFinOtherOi
  rw [hSetMkt64 otherROff (by dsimp only [otherROff]; split <;> decide) (by dsimp only [otherROff]; split <;> decide)] at hFinOtherR
  have hHandleOk : Program.handleClearDeadLeg input s = .ok () sFin := by
    unfold Program.handleClearDeadLeg
    refine step_ok hParse
      (step_ok ((prog_requireWritable_ok_iff dex s s).mpr ⟨hDexWr, rfl⟩)
      (step_ok ((prog_requireWritable_ok_iff mkt s s).mpr ⟨hMktWr, rfl⟩)
      (step_ok ((prog_requireWritable_ok_iff pfl s s).mpr ⟨hPflWr, rfl⟩)
      (step_ok ((prog_checkOwnedMagic_ok_iff dex progId DexOff.size MAGIC_DEX s s).mpr ⟨hDexOwn, hDexLen, hDexMag, rfl⟩)
      (step_ok ((prog_checkOwnedMagic_ok_iff mkt progId MktOff.size MAGIC_MARKET s s).mpr ⟨hMktOwn, hMktLen, hMktMag, rfl⟩)
      (step_ok ((prog_checkOwnedMagic_ok_iff pfl progId PflOff.size MAGIC_PORTFOLIO s s).mpr ⟨hPflOwn, hPflLen, hPflMag, rfl⟩)
      (step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hMktDex, rfl⟩)
      (step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩)
      (step_ld8 (step_req (by rw [hWD]; rfl) (step_ok hClkOk (step_ld64 (step_ok hClkFind
        (step_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hSlot)) ?_))))))))))))))
    have hClkLegMkt : accKey sClk mkt = readPubkey sClk (lp + LegOff.market) := by
      have : LegOff.market.toNat + 32 ≤ 104 := by decide
      unfold accKey
      rw [readPubkey_of_eqHi hClkHi hMktKeyHi.1 hMktKeyHi.2,
          readPubkey_of_eqHi hClkHi (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)]
      exact hLegMkt
    have h0N : (0 : UInt64).toNat = 0 := rfl
    have hSideReq : (sideU != SIDE_FLAT && rawB > 0) = true := by
      have h1 : (sideU != SIDE_FLAT) = true := bne_iff_ne.mpr hSideNe
      have h2 : decide (rawB > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [h0N]; exact hRawPos))
      simp only [h1, h2]; rfl
    refine step_ok ((prog_requireKeyEq_ok_iff ..).mpr ⟨hClkLegMkt, rfl⟩)
      (step_ld8 (step_ld64 ?_))
    rw [hClkSide, hClkRawB]
    refine step_req hSideReq (step_ok hSetOk ?_)
    rw [hWD]
    dsimp only [dData, fData, lp, sideU, rawB] at hTailOk ⊢
    exact hTailOk
  exact ⟨sFin, hHandleOk, fun _ _ hIx hIxLen hOp => by rw [dispatch_clearDeadLeg_eq hIx hIxLen hOp]; exact hHandleOk,
    hFinRSide, hFinRLt, hFinOiSide, hFinOiLe, hFinOtherOi, hFinOtherR⟩

/-- **S10 Concrete Step-Level Wind-Down Progress Lemma (`s10_winddown_step_progress`)**:
    Connects the two exhaustive S10 cases on any settled opposing wind-down pair `(pflL, pflS)`
    at `(slotL, slotS)` (`0 < oiL ≤ rMktL`, `0 < oiS ≤ rMktS`, `0 < rawL ≤ rMktL`, `0 < rawS ≤ rMktS`):
    - **Case 1 (`capL = 0 ∨ capS = 0` — non-exact ADL dust leg)**: `Op 13 ClearDeadLeg`
      (via `Program.dispatch` with `in13`) **SUCCEEDS**, strictly reducing `rawBasisSide`
      and total `rawBasisLong + rawBasisShort` while preserving `oiSide ≤ rawBasisSide'` and
      keeping the opposite side unchanged.
    - **Case 2 (`1 ≤ capL ∧ 1 ≤ capS` — positive close cap on both sides)**: `Op 15 ForceClosePair`
      (via `Program.dispatch` with `in15`) **SUCCEEDS**, strictly reducing `oiLong`, `oiShort`,
      `rawBasisLong`, `rawBasisShort`, AND total `rawBasisLong + rawBasisShort`, while preserving
      `oiLong' ≤ rawBasisLong'` and `oiShort' ≤ rawBasisShort'`.
    In **BOTH** cases, `rawBasisLong' + rawBasisShort' < rawBasisLong + rawBasisShort`! -/
theorem s10_winddown_step_progress {in13L in13S in15 : Ptr} {s : SvmState}
    {dex mkt pflL pflS : AccountView} {n13L n13S n15 : UInt64} {acc0L acc0S acc015 : AccountView}
    {ix13L ix13S ix15 : LeanSVM.ByteSlice} {progId : Ptr} {slotL slotS : UInt64}
    -- Op 13 inputs (long dust leg / short dust leg) and Op 15 input:
    (hParse13L : parseStrict3 in13L PErr.aliasedAccounts s = .ok (dex, mkt, pflL, ix13L, progId) s)
    (hIx13L    : parseIxOnly in13L s = .ok (n13L, acc0L, ix13L, progId) s)
    (hIx13LLen : ix13L.len ≥ 1) (hOp13L : s.readU8 ix13L.ptr = IxOp.clearDeadLeg)
    (hParse13S : parseStrict3 in13S PErr.aliasedAccounts s = .ok (dex, mkt, pflS, ix13S, progId) s)
    (hIx13S    : parseIxOnly in13S s = .ok (n13S, acc0S, ix13S, progId) s)
    (hIx13SLen : ix13S.len ≥ 1) (hOp13S : s.readU8 ix13S.ptr = IxOp.clearDeadLeg)
    (hParse15  : parseStrict4 in15 PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix15, progId) s)
    (hIx15     : parseIxOnly in15 s = .ok (n15, acc015, ix15, progId) s)
    (hIx15Len  : ix15.len ≥ 1) (hOp15 : s.readU8 ix15.ptr = IxOp.forceClosePair)
    -- Standard wind-down pair preconditions:
    (hSpLo    : 320 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat)
    (hMktHi   : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat)
    (hFLHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflL).toNat)
    (hFSHi    : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflS).toNat)
    (hDNW     : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW     : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64)
    (hFLNW    : (AccountView.dataPtr pflL).toNat + PflOff.size.toNat < 2 ^ 64)
    (hFSNW    : (AccountView.dataPtr pflS).toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisjDM  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDL  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pflL) PflOff.size)
    (hDisjDS  : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pflS) PflOff.size)
    (hDisjML  : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pflL) PflOff.size)
    (hDisjMS  : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pflS) PflOff.size)
    (hDisjLS  : spansDisjoint (AccountView.dataPtr pflL) PflOff.size (AccountView.dataPtr pflS) PflOff.size)
    (hDexWr   : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0)
    (hMktWr   : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hFLWr    : s.readU8 (pflL + ABI.accIsWritableOffset) ≠ 0)
    (hFSWr    : s.readU8 (pflS + ABI.accIsWritableOffset) ≠ 0)
    (hPflNe   : accKey s pflL ≠ accKey s pflS)
    (hDexOwn  : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMag  : s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX)
    (hMktOwn  : accOwner s mkt = readPubkey s progId) (hMktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hMktMag  : s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET)
    (hFLOwn   : accOwner s pflL = readPubkey s progId) (hFLLen : s.readU64 (pflL + ABI.accDataLenOffset) = PflOff.size)
    (hFLMag   : s.readU32 (AccountView.dataPtr pflL + 0) = MAGIC_PORTFOLIO)
    (hFSOwn   : accOwner s pflS = readPubkey s progId) (hFSLen : s.readU64 (pflS + ABI.accDataLenOffset) = PflOff.size)
    (hFSMag   : s.readU32 (AccountView.dataPtr pflS + 0) = MAGIC_PORTFOLIO)
    (hMktDex  : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex))
    (hFLDex   : accKey s dex = readPubkey s (AccountView.dataPtr pflL + PflOff.dex))
    (hFSDex   : accKey s dex = readPubkey s (AccountView.dataPtr pflS + PflOff.dex))
    (hWD      : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN)
    (hUnlOv   : (s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot)).toNat +
                (s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow)).toNat < 2 ^ 64)
    (hUnlGe   : s.slot ≥ s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) +
                         s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow))
    (hSlotL   : slotL.toNat < 8) (hSlotS : slotS.toNat < 8)
    (hActL    : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.active) ≠ 0)
    (hMidL    : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.marketId) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirstL  : ∀ j : Nat, j < slotL.toNat →
                  s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) (UInt64.ofNat j) + LegOff.active) = 0 ∨
                  s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) (UInt64.ofNat j) + LegOff.marketId) ≠
                    s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hMktL    : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.market))
    (hSideL   : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.side) = SIDE_LONG)
    (hRawLPos : 0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat)
    (hEntryKL : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.entryK) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.kLong))
    (hActS    : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.active) ≠ 0)
    (hMidS    : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.marketId) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hFirstS  : ∀ j : Nat, j < slotS.toNat →
                  s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) (UInt64.ofNat j) + LegOff.active) = 0 ∨
                  s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) (UInt64.ofNat j) + LegOff.marketId) ≠
                    s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    (hMktS    : accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.market))
    (hSideS   : s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.side) = SIDE_SHORT)
    (hRawSPos : 0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat)
    (hEntryKS : s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.entryK) =
                  s.readU64 (AccountView.dataPtr mkt + MktOff.kShort))
    (hOiLPos  : 0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat)
    (hOiSPos  : 0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat)
    (hOiLLeR  : (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat)
    (hOiSLeR  : (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat)
    (hLegLLeM : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat)
    (hLegSLeM : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat)
    (hAdlLLe  : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe  : (s.readU64 (AccountView.dataPtr mkt + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hActGe2  : 2 ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.activeLegs)).toNat)
    (hPnlSum  : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat ≤
                  (s.readU64 (AccountView.dataPtr mkt + MktOff.totalPosPnl)).toNat)
    (hResGe   : (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
                  (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat)
    (hTCapOv  : (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat < 2 ^ 64)
    (hLockLeL : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.lockedMm)).toNat ≤
                  (s.readU64 (AccountView.dataPtr pflL + PflOff.totalLockedMm)).toNat)
    (hCapLkL  : (s.readU64 (AccountView.dataPtr pflL + PflOff.capital)).toNat +
                (s.readU64 (AccountView.dataPtr pflL + PflOff.totalLockedMm)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat < 2 ^ 64)
    (hLockLeS : (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.lockedMm)).toNat ≤
                  (s.readU64 (AccountView.dataPtr pflS + PflOff.totalLockedMm)).toNat)
    (hCapLkS  : (s.readU64 (AccountView.dataPtr pflS + PflOff.capital)).toNat +
                (s.readU64 (AccountView.dataPtr pflS + PflOff.totalLockedMm)).toNat +
                (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat < 2 ^ 64)
    (hSyncL   : LegSyncBounds (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) slotL
                  (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)) s)
    (hSyncS   : LegSyncBounds (AccountView.dataPtr mkt) (AccountView.dataPtr pflS) slotS
                  (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)) s)
    (hMktKeyHi : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64) :
    let mData := AccountView.dataPtr mkt
    let rSum0 := (s.readU64 (mData + MktOff.rawBasisLong)).toNat + (s.readU64 (mData + MktOff.rawBasisShort)).toNat
    ∃ ixPtr s', Program.dispatch ixPtr s = .ok () s' ∧
      (ixPtr = in13L ∨ ixPtr = in13S ∨ ixPtr = in15) ∧
      (s'.readU64 (mData + MktOff.rawBasisLong)).toNat + (s'.readU64 (mData + MktOff.rawBasisShort)).toNat < rSum0 ∧
      (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
      (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat := by
  intro mData rSum0
  let lpL := Program.legPtrAt (AccountView.dataPtr pflL) slotL
  let lpS := Program.legPtrAt (AccountView.dataPtr pflS) slotS
  let capL := mulDivNat (s.readU64 (lpL + LegOff.rawBasis)).toNat
                (s.readU64 (mData + MktOff.oiLong)).toNat (s.readU64 (mData + MktOff.rawBasisLong)).toNat
  let capS := mulDivNat (s.readU64 (lpS + LegOff.rawBasis)).toNat
                (s.readU64 (mData + MktOff.oiShort)).toNat (s.readU64 (mData + MktOff.rawBasisShort)).toNat
  by_cases hCL0 : capL = 0
  · obtain ⟨s', _, hDisp, _, hRLt, hOiEq, hOiLe, hOtherOi, hOtherR⟩ :=
      op13_clearDeadLeg_winddown_succeeds hParse13L (by omega) hSpHi hDexHi hMktHi hFLHi hDNW hMNW hFLNW
        hDisjDM hDisjDL hDisjML hDexWr hMktWr hFLWr hDexOwn hDexLen hDexMag hMktOwn hMktLen hMktMag
        hFLOwn hFLLen hFLMag hMktDex hFLDex hWD hSlotL hActL hMidL hFirstL hMktKeyHi hMktL
        (by rw [hSideL]; decide) hRawLPos
        (by rw [hSideL, show (SIDE_LONG == SIDE_LONG) = true from rfl]; exact hEntryKL)
        (by omega) hAdlLLe hAdlSLe (by omega) (by omega) hResGe hCapLkL (by omega) hLockLeL hSyncL
        (by dsimp only; rw [hSideL, show (SIDE_LONG == SIDE_LONG) = true from rfl]; exact hLegLLeM)
        (by dsimp only; rw [hSideL, show (SIDE_LONG == SIDE_LONG) = true from rfl]; exact hOiLLeR)
        (by dsimp only; rw [hSideL, show (SIDE_LONG == SIDE_LONG) = true from rfl]; exact Or.inr hCL0)
    rw [hSideL, show (SIDE_LONG == SIDE_LONG) = true from rfl] at hRLt hOiEq hOiLe hOtherOi hOtherR
    simp only [↓reduceIte] at hRLt hOiEq hOiLe hOtherOi hOtherR
    have hOtherRN := congrArg UInt64.toNat hOtherR
    dsimp only [rSum0, mData] at hRLt hOiLe hOtherRN ⊢
    refine ⟨in13L, s', hDisp _ _ hIx13L hIx13LLen hOp13L, Or.inl rfl, by omega, hOiLe, ?_⟩
    rw [hOtherOi, hOtherR]; exact hOiSLeR
  · by_cases hCS0 : capS = 0
    · obtain ⟨s', _, hDisp, _, hRLt, hOiEq, hOiLe, hOtherOi, hOtherR⟩ :=
        op13_clearDeadLeg_winddown_succeeds hParse13S (by omega) hSpHi hDexHi hMktHi hFSHi hDNW hMNW hFSNW
          hDisjDM hDisjDS hDisjMS hDexWr hMktWr hFSWr hDexOwn hDexLen hDexMag hMktOwn hMktLen hMktMag
          hFSOwn hFSLen hFSMag hMktDex hFSDex hWD hSlotS hActS hMidS hFirstS hMktKeyHi hMktS
          (by rw [hSideS]; decide) hRawSPos
          (by rw [hSideS, show (SIDE_SHORT == SIDE_LONG) = false from rfl]; exact hEntryKS)
          (by omega) hAdlLLe hAdlSLe (by omega) (by omega) hResGe hCapLkS (by omega) hLockLeS hSyncS
          (by dsimp only; rw [hSideS, show (SIDE_SHORT == SIDE_LONG) = false from rfl]; exact hLegSLeM)
          (by dsimp only; rw [hSideS, show (SIDE_SHORT == SIDE_LONG) = false from rfl]; exact hOiSLeR)
          (by dsimp only; rw [hSideS, show (SIDE_SHORT == SIDE_LONG) = false from rfl]; exact Or.inr hCS0)
      rw [hSideS, show (SIDE_SHORT == SIDE_LONG) = false from rfl] at hRLt hOiEq hOiLe hOtherOi hOtherR
      simp only [Bool.false_eq_true, ↓reduceIte] at hRLt hOiEq hOiLe hOtherOi hOtherR
      have hOtherRN := congrArg UInt64.toNat hOtherR
      dsimp only [rSum0, mData] at hRLt hOiLe hOtherRN ⊢
      refine ⟨in13S, s', hDisp _ _ hIx13S hIx13SLen hOp13S, Or.inr (Or.inl rfl), by omega, ?_, hOiLe⟩
      rw [hOtherOi, hOtherR]; exact hOiLLeR
    · obtain ⟨s', _, hDisp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDropRL, hDropRS, hOiL'Le, hOiS'Le⟩ :=
        op15_forceClosePair_succeeds hParse15 hSpLo hSpHi hDexHi hMktHi hFLHi hFSHi hDNW hMNW hFLNW hFSNW
          hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS hDexWr hMktWr hFLWr hFSWr hPflNe
          hDexOwn hDexLen hDexMag hMktOwn hMktLen hMktMag hFLOwn hFLLen hFLMag hFSOwn hFSLen hFSMag
          hMktDex hFLDex hFSDex hWD hUnlOv hUnlGe hSlotL hSlotS
          hActL hMidL hFirstL hMktL hSideL hRawLPos hEntryKL
          hActS hMidS hFirstS hMktS hSideS hRawSPos hEntryKS
          hOiLPos hOiSPos hOiLLeR hOiSLeR hLegLLeM hLegSLeM hAdlLLe hAdlSLe hActGe2
          hPnlSum hResGe hTCapOv hLockLeL hCapLkL hLockLeS hCapLkS
          hSyncL.1 hSyncL.2.1 hSyncL.2.2.1 hSyncL.2.2.2.1 hSyncL.2.2.2.2.1
          hSyncS.1 hSyncS.2.1 hSyncS.2.2.1 hSyncS.2.2.2.1 hSyncS.2.2.2.2.1
          hMktKeyHi (Nat.pos_of_ne_zero hCL0) (Nat.pos_of_ne_zero hCS0)
      dsimp only [rSum0, mData] at hDropRL hDropRS hOiL'Le hOiS'Le ⊢
      exact ⟨in15, s', hDisp _ _ hIx15 hIx15Len hOp15, Or.inr (Or.inr rfl), by omega, hOiL'Le, hOiS'Le⟩

/-- **THEOREM 4c (`unrelated_dead_market_never_blocks_exit` — Cross-Market Noninterference via `ReadsWithin`)**:
    Directly invokes `LeanSVM.Verify.ReadsWithin.cross_market_noninterference`:
    For ANY Solana handler `m` whose read & write footprint is disjoint from a dead/stale/
    wind-down/bankrupt market `mktDead` (`ReadsWithin R m`, `WritesWithin W m`, where
    `R x → ¬ inSpan (AccountView.dataPtr mktDead) MktOff.size x`):
    if `m` succeeds in a state `s₁` with `mktDead` healthy, then `m` produces the **EXACT SAME
    SUCCESSFUL RESULT** in ANY state `s₂` where `mktDead`'s compact `400`-byte account data
    has been arbitrarily corrupted, stalled, wound down, or bankrupted — and preserves every
    non-`W` byte identically! -/
theorem unrelated_dead_market_never_blocks_exit
    {α : Type} {R W : UInt64 → Prop} {m : SolanaM α}
    (hR : ReadsWithin R m) (hW : WritesWithin W m)
    (mktDead : AccountView)
    (hDisj : ∀ x, R x → ¬ inSpan (AccountView.dataPtr mktDead) MktOff.size x)
    {s₁ s₂ s₁' : SvmState} {a : α}
    (hAgreeOutsideDead : ∀ x, ¬ inSpan (AccountView.dataPtr mktDead) MktOff.size x → s₁.mem x = s₂.mem x)
    (hAgreeMeta : StateAgreeOn (fun _ => False) s₁ s₂)
    (hOk : m s₁ = .ok a s₁') :
    ∃ s₂', m s₂ = .ok a s₂' ∧ StateAgreeOn R s₁' s₂' ∧ memEqOutside s₂'.mem s₂.mem W :=
  ReadsWithin.cross_market_noninterference hR hW
    { hAgreeMeta with mem_eq := fun x hx => hAgreeOutsideDead x (hDisj x hx) } hOk

end Percolator.Verify.Liveness
