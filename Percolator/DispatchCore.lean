/-
  Percolator.DispatchCore — Shared Pure-Kernel Foundation for Non-Circular 24-Opcode Verification

  Provides the shared, 100% pure-kernel (`[propext, Classical.choice, Quot.sound]` ONLY,
  0 `sorry`, 0 `bv_decide`, 0 warnings) primitives for proving `Program.dispatch` preservation
  across ALL 24 opcodes with prices/k/ADL/insFronted/realizedPool/deficitMode ALL FREE:
    1. Core Solana memory-region constants (`STACK_MEM_HI = 0x300000000`, `ACC_MEM_LO = 0x400000000`),
       `Pubkey`, `splTokenProgId`, `splBalance`, `inSpan`, `spansDisjoint`, `memEqRange`,
       `memEqOutside`, `dexStockEqMem`, `AgaveOwnerRule`, `SplTokenV1RuntimeLaw`.
    2. Pure-kernel memory-write / `readU64` / `readU32` / `SolanaM` eliminators.
    3. `AccMemUnchanged`: reflexive & transitive account-memory frame predicate satisfied by EVERY
       read-only & stack-only helper in `Percolator.Program` (collapses 30+ checks/loops per handler!).
    4. Exact protocol-favorable rounding direction theorems across EVERY floor/ceil `mulDiv` in
       `Percolator.Program` (settlement gain/loss, asymmetric-ADL oracle Δk, trade fees, winner
       haircut payouts, post-ADL rawBasis minting, liquidation OI removal, insurance LP share
       mint/burn).
    5. Universal list-fold aggregate sum preservation lemmas (`foldl_sum_*`) for lifting single-
       and two-account conservation proofs to `WorldInv`'s global sums.
-/
import LeanSVM
import Percolator.Layout
import Percolator.Program

namespace Percolator.UserSecurity

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Percolator.Program

/-! ===========================================================================
    SECTION 1: CORE MEMORY REGIONS, PUBKEYS, SPL TOKEN & RUNTIME LAWS
    =========================================================================== -/

/-- Upper bound of the sBPF stack region (`stackSp` starts at `0x200001000` and only grows downward). -/
def STACK_MEM_HI : UInt64 := 0x300000000

/-- Lower bound of the Solana account/input memory region (`0x400000000`, strictly above stack!). -/
def ACC_MEM_LO : UInt64 := 0x400000000

/-- 32-byte Solana Pubkey stored as 4 little-endian `UInt64` words. -/
structure Pubkey where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Repr

/-- Canonical SPL Token v1 Program ID (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`). -/
def splTokenProgId : Pubkey :=
  ⟨SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3⟩

/-- Canonical SPL Token v1 `Account` byte layout (165 bytes). -/
def SPL_TOKEN_SIZE       : UInt64 := 165
def SPL_TOKEN_MINT_OFF   : UInt64 := 0   -- 32B mint pubkey
def SPL_TOKEN_OWNER_OFF  : UInt64 := 32  -- 32B authority/owner pubkey
def SPL_TOKEN_AMOUNT_OFF : UInt64 := 64  -- u64 token balance
def SPL_TOKEN_STATE_OFF  : UInt64 := 108 -- u8 state (1 = Initialized, 2 = Frozen)

/-- Read a 32-byte `Pubkey` directly from `SvmState.mem`. -/
def readPubkey (s : SvmState) (ptr : Ptr) : Pubkey :=
  ⟨s.readU64 ptr, s.readU64 (ptr + 8), s.readU64 (ptr + 16), s.readU64 (ptr + 24)⟩

/-- Write a 32-byte `Pubkey` directly into `SvmState.mem`. -/
def writePubkey (s : SvmState) (ptr : Ptr) (k : Pubkey) : SvmState :=
  (((s.writeU64 ptr k.w0).writeU64 (ptr + 8) k.w1).writeU64 (ptr + 16) k.w2).writeU64 (ptr + 24) k.w3

/-- Read live SPL Token v1 token balance (`amount : u64` at byte offset 64 of account data). -/
def splBalance (s : SvmState) (tokBase : Ptr) : Nat :=
  (s.readU64 (AccountView.dataPtr tokBase + SPL_TOKEN_AMOUNT_OFF)).toNat

/-- Address `a` lies inside the byte span `[base, base + len)`. -/
def inSpan (base len a : UInt64) : Prop :=
  base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len.toNat

/-- Two byte spans `[b1, b1+l1)` and `[b2, b2+l2)` are disjoint. -/
def spansDisjoint (b1 l1 b2 l2 : UInt64) : Prop :=
  b1.toNat + l1.toNat ≤ b2.toNat ∨ b2.toNat + l2.toNat ≤ b1.toNat

/-- Two memory functions agree on every byte in `[base, base + len)`. -/
def memEqRange (m1 m2 : UInt64 → UInt8) (base len : UInt64) : Prop :=
  ∀ a : UInt64, inSpan base len a → m1 a = m2 a

/-- Two memory functions agree on every byte OUTSIDE `[base, base + len)`. -/
def memEqOutside (m1 m2 : UInt64 → UInt8) (base len : UInt64) : Prop :=
  ∀ a : UInt64, ¬ inSpan base len a → m1 a = m2 a

/-- **Agave CPI Account-Owner Rule** (runtime TCB law — NOT about Percolator!):
    a CPI callee program `calleeProg` may ONLY mutate account data bytes of accounts whose
    `owner` equals `calleeProg` (never foreign program accounts!). -/
def AgaveOwnerRule (calleeProg : Pubkey) (s : SvmState) (inv : CpiInvocation) : Prop :=
  ∀ accBase accDataLen : UInt64,
    readPubkey s (AccountView.ownerPtr accBase) ≠ calleeProg →
    accDataLen.toNat < 2 ^ 64 →
    (AccountView.dataPtr accBase).toNat + accDataLen.toNat < 2 ^ 64 →
    let res := s.cpiHandler s.mem inv
    ∀ a : UInt64, inSpan (AccountView.dataPtr accBase) accDataLen a → res.2 a = s.mem a

/-- Account `acc` is an SPL Token v1 account (`owner == TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`
    and `dataLen == 165`), enforced by Solana's SPL Token v1 program on every `TransferChecked`. -/
abbrev SplTokAcc (s : SvmState) (acc : AccountView) : Prop :=
  readPubkey s (AccountView.ownerPtr acc) = splTokenProgId ∧
  s.readU64 (acc + ABI.accDataLenOffset) = SPL_TOKEN_SIZE

/-- Account `a`'s 88-byte header (`[a, a+88)`) is disjoint from `[base, base+sz)`.
    Holds for EVERY pair of account slots `a, b` (including `a = b` when `base = dataPtr b`). -/
abbrev HdrDisj (a base sz : UInt64) : Prop := spansDisjoint a 88 base sz

/-- Type of a pluggable Solana CPI callee handler in `LeanSVM.SvmState`. -/
abbrev CpiHandler := (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)

/-- **SPL Token v1 CPI Runtime Soundness Law** (canonical `Tokenkeg` program semantics for `handler`):
    1. `tokenTransferChecked` / `tokenTransferCheckedSigned` (when `tokProg = splTokenProgId` and
       `s.cpiHandler = handler`):
       - If `src ≠ dst`, transfers exact `amt` from `src.amount` to `dst.amount` (checking
         `amt ≤ splBalance s src`, `src`/`dst` SPL Token v1 accounts with `owner = Tokenkeg`
         and `dataLen = 165`, and `auth` is `src.owner` or valid delegate when unsigned),
         preserving ALL memory `≥ accMemLo` outside the two 8-byte SPL `amount` slots
         (plus optional delegate slot on `src`), `stackSp ≤ s.stackSp`, and `s'.cpiHandler = handler`!
       - If `src = dst`, leaves `src.amount` and all other memory `≥ accMemLo` (outside optional
         delegate slot) unchanged, `stackSp ≤ s.stackSp`, and `s'.cpiHandler = handler`! -/
def SplTokenV1RuntimeLaw (accMemLo : UInt64) (handler : CpiHandler) : Prop :=
  (∀ tokProg src mint dst auth amt dec s s',
    s.cpiHandler = handler →
    readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId →
    tokenTransferChecked tokProg src mint dst auth amt dec s = .ok () s' →
    amt.toNat ≤ splBalance s src ∧
    SplTokAcc s src ∧
    SplTokAcc s dst ∧
    (readPubkey s (AccountView.dataPtr src + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr auth) ∨
      s.readU32 (AccountView.dataPtr src + 72) = 1) ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    s.stackSp.toNat - 512 ≤ s'.stackSp.toNat ∧
    (src ≠ dst →
      splBalance s' src = splBalance s src - amt.toNat ∧
      splBalance s' dst = splBalance s dst + amt.toNat ∧
      (∀ a : UInt64, accMemLo.toNat ≤ a.toNat →
        ¬ inSpan (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF) 8 a →
        ¬ inSpan (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF) 8 a →
        (s.readU32 (AccountView.dataPtr src + 72) = 0 ∨ ¬ inSpan (AccountView.dataPtr src + 72) 57 a) →
        s'.mem a = s.mem a)) ∧
    (src = dst →
      splBalance s' src = splBalance s src ∧
      (∀ a : UInt64, accMemLo.toNat ≤ a.toNat →
        (s.readU32 (AccountView.dataPtr src + 72) = 0 ∨ ¬ inSpan (AccountView.dataPtr src + 72) 57 a) →
        s'.mem a = s.mem a))) ∧
  (∀ tokProg src mint dst pda amt dec tag keySeed bump s s',
    s.cpiHandler = handler →
    readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId →
    tokenTransferCheckedSigned tokProg src mint dst pda amt dec tag keySeed bump s = .ok () s' →
    amt.toNat ≤ splBalance s src ∧
    SplTokAcc s src ∧
    SplTokAcc s dst ∧
    readPubkey s (AccountView.dataPtr src + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr pda) ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    s.stackSp.toNat - 512 ≤ s'.stackSp.toNat ∧
    (src ≠ dst →
      splBalance s' src = splBalance s src - amt.toNat ∧
      splBalance s' dst = splBalance s dst + amt.toNat ∧
      (∀ a : UInt64, accMemLo.toNat ≤ a.toNat →
        ¬ inSpan (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF) 8 a →
        ¬ inSpan (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF) 8 a →
        s'.mem a = s.mem a)) ∧
    (src = dst →
      splBalance s' src = splBalance s src ∧
      (∀ a : UInt64, accMemLo.toNat ≤ a.toNat → s'.mem a = s.mem a)))

/-- Solana `invoke_signed` PDA seed injectivity for `handler`: since `vaultPdaKey` is an off-curve PDA
    derived from `[TAG_DEX_VAULT, dexKey, bump]`, any successful `tokenTransferCheckedSigned`
    debiting an SPL token account whose owner is `vaultPdaKey` must pass `keySeed = dexKey`. -/
def PdaSeedUniqueLaw (dexKey vaultPdaKey : Pubkey) (handler : CpiHandler) : Prop :=
  ∀ tokProg src mint dst pda amt dec tag keySeed bump s s',
    s.cpiHandler = handler →
    readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId →
    tokenTransferCheckedSigned tokProg src mint dst pda amt dec tag keySeed bump s = .ok () s' →
    readPubkey s (AccountView.dataPtr src + SPL_TOKEN_OWNER_OFF) = vaultPdaKey →
    readPubkey s keySeed = dexKey

/-- SystemProgram + TokenInitializeAccount3 runtime isolation law for `Op 0 InitDex` under `handler`:
    - `SystemInstruction::Transfer` only modifies `lamports` (`@ +72..80`) of `src` and `dst`,
    - `SystemInstruction::Allocate` requires `dataLen == 0` (`AccountAlreadyInUse` otherwise!)
      and sets `acc.dataLen := sz`,
    - `SystemInstruction::Assign` only modifies `owner` (`@ +40..72`) of `acc`,
    - `SPL Token InitializeAccount3` requires uninitialized state byte `0` (`SPL_TOKEN_STATE_OFF`),
    so `Op 0 InitDex` can NEVER mutate any existing initialized `Dex`, `Market`, `Portfolio`, or `vaultTok`! -/
def InitDexCpiRuntimeLaw (accMemLo : UInt64) (handler : CpiHandler) : Prop :=
  (∀ sysProg src dst lam s s',
    s.cpiHandler = handler →
    systemTransfer sysProg src dst lam s = .ok () s' →
    s'.cpiHandler = handler ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ a : UInt64, accMemLo.toNat ≤ a.toNat →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 a →
      ¬ inSpan (dst + ABI.accLamportsOffset) 8 a → s'.mem a = s.mem a)) ∧
  (∀ sysProg acc sz tag seed bump s s',
    s.cpiHandler = handler →
    systemAllocateSigned sysProg acc sz tag seed bump s = .ok () s' →
    s'.cpiHandler = handler ∧
    s.readU64 (acc + ABI.accDataLenOffset) = 0 ∧
    s'.readU64 (acc + ABI.accDataLenOffset) = sz ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ a : UInt64, accMemLo.toNat ≤ a.toNat →
      ¬ inSpan acc (88 + sz) a → s'.mem a = s.mem a)) ∧
  (∀ sysProg acc owner tag seed bump s s',
    s.cpiHandler = handler →
    systemAssignSigned sysProg acc owner tag seed bump s = .ok () s' →
    s'.cpiHandler = handler ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ a : UInt64, accMemLo.toNat ≤ a.toNat →
      ¬ inSpan (AccountView.ownerPtr acc) 32 a → s'.mem a = s.mem a)) ∧
  (∀ tokProg acc mint ownerPtr s s',
    s.cpiHandler = handler →
    tokenInitializeAccount3 tokProg acc mint ownerPtr s = .ok () s' →
    s'.cpiHandler = handler ∧
    s.readU8 (AccountView.dataPtr acc + SPL_TOKEN_STATE_OFF) = 0 ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ a : UInt64, accMemLo.toNat ≤ a.toNat →
      ¬ inSpan (AccountView.dataPtr acc) SPL_TOKEN_SIZE a → s'.mem a = s.mem a))

/-- 5-bucket DEX stock equality directly on `SvmState.mem`. -/
def dexStockEqMem (s : SvmState) (dData : Ptr) : Prop :=
  (s.readU64 (dData + DexOff.totalCapital)).toNat +
  (s.readU64 (dData + DexOff.totalInsurance)).toNat +
  (s.readU64 (dData + DexOff.totalResidual)).toNat +
  (s.readU64 (dData + DexOff.totalSurplus)).toNat +
  (s.readU64 (dData + DexOff.totalRewards)).toNat =
  (s.readU64 (dData + DexOff.vaultBalance)).toNat

/-! ===========================================================================
    SECTION 2: PURE-KERNEL MEMORY, WORD-WRITE & SOLANAM ELIMINATORS
    =========================================================================== -/

theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  congr 1; apply BitVec.eq_of_toNat_eq; exact h

theorem u64_add_toNat_noWrap (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem u64_sub_toNat_noWrap' (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

theorem mem_writeU8_other (s : SvmState) (p a : UInt64) (v : UInt8) (hne : a ≠ p) :
    (s.writeU8 p v).mem a = s.mem a := by
  unfold SvmState.writeU8; dsimp only
  have hb : (a == p) = false := by
    cases h : (a == p) with
    | false => rfl
    | true  => exact absurd (beq_iff_eq.mp h) hne
  simp [hb]

theorem mem_writeU8_same (s : SvmState) (p : UInt64) (v : UInt8) :
    (s.writeU8 p v).mem p = v := by
  unfold SvmState.writeU8; simp

theorem mem_writeU16_outside_pure (s : SvmState) (p a : UInt64) (v : UInt16)
    (hp : p.toNat + 2 < 2 ^ 64)
    (hout : ¬ (p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 2)) :
    (s.writeU16 p v).mem a = s.mem a := by
  unfold SvmState.writeU16; dsimp only
  have h1 : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap p 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega)
  have hne1 : a ≠ p + 1 := fun h => hout ⟨by rw [h]; omega, by rw [h]; omega⟩
  have hne0 : a ≠ p := fun h => hout ⟨by rw [h]; omega, by rw [h]; omega⟩
  rw [mem_writeU8_other _ _ _ _ hne1, mem_writeU8_other _ _ _ _ hne0]

theorem mem_writeU32_outside_pure (s : SvmState) (p a : UInt64) (v : UInt32)
    (hp : p.toNat + 4 < 2 ^ 64)
    (hout : ¬ (p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 4)) :
    (s.writeU32 p v).mem a = s.mem a := by
  unfold SvmState.writeU32; dsimp only
  have h2 : (p + 2).toNat = p.toNat + 2 := u64_add_toNat_noWrap p 2 (by have : (2 : UInt64).toNat = 2 := rfl; omega)
  rw [mem_writeU16_outside_pure _ (p + 2) a _ (by omega) (fun ⟨h1, h3⟩ => hout ⟨by omega, by omega⟩),
      mem_writeU16_outside_pure _ p a _ (by omega) (fun ⟨h1, h3⟩ => hout ⟨by omega, by omega⟩)]

theorem mem_writeU64_outside_pure (s : SvmState) (p a : UInt64) (v : UInt64)
    (hp : p.toNat + 8 < 2 ^ 64)
    (hout : ¬ (p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8)) :
    (s.writeU64 p v).mem a = s.mem a :=
  LeanSVM.CPI.mem_writeU64_outside_nat s p a v hp (by omega)

theorem readU64_writeU64_same_pure (s : SvmState) (p v : UInt64) :
    (s.writeU64 p v).readU64 p = v :=
  SvmState.readU64_writeU64_same s p v

theorem readU64_eq_of_mem_eq (s1 s2 : SvmState) (q : UInt64)
    (hq : q.toNat + 8 < 2 ^ 64)
    (h0 : s1.mem q = s2.mem q)
    (h1 : s1.mem (q + 1) = s2.mem (q + 1))
    (h2 : s1.mem (q + 2) = s2.mem (q + 2))
    (h3 : s1.mem (q + 3) = s2.mem (q + 3))
    (h4 : s1.mem (q + 4) = s2.mem (q + 4))
    (h5 : s1.mem (q + 5) = s2.mem (q + 5))
    (h6 : s1.mem (q + 6) = s2.mem (q + 6))
    (h7 : s1.mem (q + 7) = s2.mem (q + 7)) :
    s1.readU64 q = s2.readU64 q := by
  have p41 : q + 4 + 1 = q + 5 := by
    apply u64_eq_of_toNat
    have h4n : (q + 4).toNat = q.toNat + 4 := u64_add_toNat_noWrap q 4 (by have : (4 : UInt64).toNat = 4 := rfl; omega)
    rw [u64_add_toNat_noWrap (q + 4) 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega),
        u64_add_toNat_noWrap q 5 (by have : (5 : UInt64).toNat = 5 := rfl; omega), h4n]; rfl
  have p42 : q + 4 + 2 = q + 6 := by
    apply u64_eq_of_toNat
    have h4n : (q + 4).toNat = q.toNat + 4 := u64_add_toNat_noWrap q 4 (by have : (4 : UInt64).toNat = 4 := rfl; omega)
    rw [u64_add_toNat_noWrap (q + 4) 2 (by have : (2 : UInt64).toNat = 2 := rfl; omega),
        u64_add_toNat_noWrap q 6 (by have : (6 : UInt64).toNat = 6 := rfl; omega), h4n]; rfl
  have p43 : q + 4 + 3 = q + 7 := by
    apply u64_eq_of_toNat
    have h4n : (q + 4).toNat = q.toNat + 4 := u64_add_toNat_noWrap q 4 (by have : (4 : UInt64).toNat = 4 := rfl; omega)
    rw [u64_add_toNat_noWrap (q + 4) 3 (by have : (3 : UInt64).toNat = 3 := rfl; omega),
        u64_add_toNat_noWrap q 7 (by have : (7 : UInt64).toNat = 7 := rfl; omega), h4n]; rfl
  unfold SvmState.readU64 SvmState.readU32
  rw [p41, p42, p43, h0, h1, h2, h3, h4, h5, h6, h7]

theorem readU64_eq_of_mem_span_pure (s1 s2 : SvmState) (q : UInt64)
    (hq : q.toNat + 8 < 2 ^ 64)
    (hmem : ∀ a : UInt64, q.toNat ≤ a.toNat → a.toNat < q.toNat + 8 → s1.mem a = s2.mem a) :
    s1.readU64 q = s2.readU64 q := by
  have hb : ∀ k : UInt64, k.toNat < 8 → s1.mem (q + k) = s2.mem (q + k) := by
    intro k hk; have hqk := u64_add_toNat_noWrap q k (by omega)
    exact hmem (q + k) (by omega) (by omega)
  exact readU64_eq_of_mem_eq s1 s2 q hq
    (hmem q (Nat.le_refl _) (by omega))
    (hb 1 (by decide)) (hb 2 (by decide)) (hb 3 (by decide))
    (hb 4 (by decide)) (hb 5 (by decide)) (hb 6 (by decide)) (hb 7 (by decide))

theorem readU64_writeU64_disjoint_pure (s : SvmState) (p q v : UInt64)
    (hp : p.toNat + 8 < 2 ^ 64) (hq : q.toNat + 8 < 2 ^ 64)
    (hdisj : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU64 p v).readU64 q = s.readU64 q :=
  readU64_eq_of_mem_span_pure _ _ q hq (fun a ha1 ha2 =>
    mem_writeU64_outside_pure s p a v hp (fun ⟨h1, h2⟩ => by omega))

theorem readU64_writeU64_sameAcc_disj (s : SvmState) (base o1 o2 v : UInt64) (sz : UInt64)
    (hb : base.toNat + sz.toNat < 2 ^ 64)
    (ho1 : o1.toNat + 8 ≤ sz.toNat) (ho2 : o2.toNat + 8 ≤ sz.toNat)
    (hdisj : o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) :
    (s.writeU64 (base + o1) v).readU64 (base + o2) = s.readU64 (base + o2) := by
  have h1 := u64_add_toNat_noWrap base o1 (by omega)
  have h2 := u64_add_toNat_noWrap base o2 (by omega)
  exact readU64_writeU64_disjoint_pure s (base + o1) (base + o2) v
    (by omega) (by omega)
    (match hdisj with | Or.inl h => Or.inl (by omega) | Or.inr h => Or.inr (by omega))

theorem readU64_eq_of_memEqRange {m1 m2 : UInt64 → UInt8} {base sz off : UInt64}
    (s1 s2 : SvmState) (h1 : s1.mem = m1) (h2 : s2.mem = m2)
    (heq : memEqRange m1 m2 base sz)
    (hb : base.toNat + sz.toNat < 2 ^ 64)
    (hoff : off.toNat + 8 ≤ sz.toNat) :
    s1.readU64 (base + off) = s2.readU64 (base + off) := by
  have hbo := u64_add_toNat_noWrap base off (by omega)
  apply readU64_eq_of_mem_span_pure s1 s2 (base + off) (by omega)
  intro a ha1 ha2; rw [h1, h2]; exact heq a ⟨by omega, by omega⟩

theorem readU32_eq_of_memEqRange {m1 m2 : UInt64 → UInt8} {base sz off : UInt64}
    (s1 s2 : SvmState) (h1 : s1.mem = m1) (h2 : s2.mem = m2)
    (heq : memEqRange m1 m2 base sz)
    (hb : base.toNat + sz.toNat < 2 ^ 64)
    (hoff : off.toNat + 4 ≤ sz.toNat) :
    s1.readU32 (base + off) = s2.readU32 (base + off) := by
  have hbo := u64_add_toNat_noWrap base off (by omega)
  have hbyte : ∀ k : UInt64, k.toNat < 4 → s1.mem (base + off + k) = s2.mem (base + off + k) := by
    intro k hk; rw [h1, h2]; apply heq
    have hbok := u64_add_toNat_noWrap (base + off) k (by omega)
    exact ⟨by omega, by omega⟩
  have hb0 : s1.mem (base + off) = s2.mem (base + off) := by
    have := hbyte 0 (by decide); simpa using this
  unfold SvmState.readU32
  rw [hb0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide)]

theorem readPubkey_eq_of_mem_span_pure (s1 s2 : SvmState) (p : Ptr)
    (hp : p.toNat + 32 < 2 ^ 64)
    (hmem : ∀ a : UInt64, p.toNat ≤ a.toNat → a.toNat < p.toNat + 32 → s1.mem a = s2.mem a) :
    readPubkey s1 p = readPubkey s2 p := by
  unfold readPubkey
  have hEq : ∀ off : UInt64, off.toNat + 8 ≤ 32 → s1.readU64 (p + off) = s2.readU64 (p + off) := by
    intro off hoff; have hpo := u64_add_toNat_noWrap p off (by omega)
    exact readU64_eq_of_mem_span_pure s1 s2 (p + off) (by omega) (fun a ha1 ha2 => hmem a (by omega) (by omega))
  have h0 : s1.readU64 p = s2.readU64 p := by
    have := hEq 0 (by decide); rw [UInt64.add_zero] at this; exact this
  rw [h0, hEq 8 (by decide), hEq 16 (by decide), hEq 24 (by decide)]

theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') :
    ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  change (SolanaM.bind m f) s = .ok b s' at h
  unfold SolanaM.bind at h
  cases hm : m s with
  | err e s1 => rw [hm] at h; cases h
  | ok a s1  => rw [hm] at h; exact ⟨a, s1, rfl, h⟩

theorem require_ok_elim {c : Bool} {e : UInt64} {s s' : SvmState}
    (h : SolanaM.require c e s = .ok () s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  cases hc : c
  · simp [hc, SolanaM.fail] at h
  · simp [hc, SolanaM.pure] at h; exact ⟨rfl, h.symm⟩

theorem rawLoadU8_ok_pure {p : UInt64} {s s' : SvmState} {v : UInt8}
    (h : rawLoadU8 p s = .ok v s') : v = s.readU8 p ∧ s' = s := by
  unfold rawLoadU8 at h; injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩

theorem rawLoadU64_ok_pure {p : UInt64} {s s' : SvmState} {v : UInt64}
    (h : rawLoadU64 p s = .ok v s') : v = s.readU64 p ∧ s' = s := by
  unfold rawLoadU64 at h; injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩

theorem loadU8_ok_pure {base off : UInt64} {s s' : SvmState} {v : UInt8}
    (h : loadU8 base off s = .ok v s') : v = s.readU8 (base + off) ∧ s' = s := by
  unfold loadU8 rawLoadU8 at h; injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩

theorem loadU16_ok_pure {base off : UInt64} {s s' : SvmState} {v : UInt16}
    (h : loadU16 base off s = .ok v s') : v = s.readU16 (base + off) ∧ s' = s := by
  unfold loadU16 rawLoadU16 at h; injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩

theorem loadU32_ok_pure {base off : UInt64} {s s' : SvmState} {v : UInt32}
    (h : loadU32 base off s = .ok v s') : v = s.readU32 (base + off) ∧ s' = s := by
  unfold loadU32 rawLoadU32 at h; injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩

theorem loadU64_ok_pure {base off : UInt64} {s s' : SvmState} {v : UInt64}
    (h : loadU64 base off s = .ok v s') : v = s.readU64 (base + off) ∧ s' = s := by
  unfold loadU64 rawLoadU64 at h; injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩

theorem storeU8_ok_pure {base off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : storeU8 base off v s = .ok () s') : s' = s.writeU8 (base + off) v := by
  unfold storeU8 rawStoreU8 at h; injection h with _ h2; exact h2.symm

theorem storeU16_ok_pure {base off : UInt64} {v : UInt16} {s s' : SvmState}
    (h : storeU16 base off v s = .ok () s') : s' = s.writeU16 (base + off) v := by
  unfold storeU16 rawStoreU16 at h; injection h with _ h2; exact h2.symm

theorem storeU32_ok_pure {base off : UInt64} {v : UInt32} {s s' : SvmState}
    (h : storeU32 base off v s = .ok () s') : s' = s.writeU32 (base + off) v := by
  unfold storeU32 rawStoreU32 at h; injection h with _ h2; exact h2.symm

theorem storeU64_ok_pure {base off v : UInt64} {s s' : SvmState}
    (h : storeU64 base off v s = .ok () s') : s' = s.writeU64 (base + off) v := by
  unfold storeU64 rawStoreU64 at h; injection h with _ h2; exact h2.symm

theorem log64_ok_pure {a b c d e : UInt64} {s s' : SvmState}
    (h : log64 a b c d e s = .ok () s') :
    s'.mem = s.mem ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler := by
  unfold log64 sysLog64 at h; injection h with _ h2; subst s'; exact ⟨rfl, rfl, rfl, rfl⟩

theorem checkedAdd64_ok_pure {a b r : UInt64} {s s' : SvmState}
    (h : checkedAdd64 a b s = .ok r s') :
    r = a + b ∧ a.toNat + b.toNat < 2 ^ 64 ∧ r.toNat = a.toNat + b.toNat ∧ s' = s := by
  unfold checkedAdd64 at h
  obtain ⟨_, s1, hr, hp⟩ := bind_ok_elim h
  have ⟨hge, hs1⟩ := require_ok_elim hr; subst s1
  simp only [Pure.pure, SolanaM.pure] at hp
  injection hp with hr' hs'; subst r; subst s'
  have hgeNat : a.toNat ≤ (a + b).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hge)
  have hNoWrap : a.toNat + b.toNat < 2 ^ 64 := by
    have ha := a.toNat_lt; have hb := b.toNat_lt
    by_cases hlt : a.toNat + b.toNat < 2 ^ 64
    · exact hlt
    · exfalso
      have hmod : (a + b).toNat = a.toNat + b.toNat - 2 ^ 64 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_sub_mod (by omega) |>.trans (Nat.mod_eq_of_lt (by omega))
      omega
  exact ⟨rfl, hNoWrap, u64_add_toNat_noWrap a b hNoWrap, rfl⟩

theorem checkedSub64_ok_pure {a b err r : UInt64} {s s' : SvmState}
    (h : checkedSub64 a b err s = .ok r s') :
    r = a - b ∧ b.toNat ≤ a.toNat ∧ r.toNat = a.toNat - b.toNat ∧ s' = s := by
  unfold checkedSub64 at h
  obtain ⟨_, s1, hr, hp⟩ := bind_ok_elim h
  have ⟨hge, hs1⟩ := require_ok_elim hr; subst s1
  simp only [Pure.pure, SolanaM.pure] at hp
  injection hp with hr' hs'; subst r; subst s'
  have hle : b.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hge)
  exact ⟨rfl, hle, UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr hle), rfl⟩

theorem addU64At_ok_pure {base off delta : UInt64} {s s' : SvmState}
    (h : addU64At base off delta s = .ok () s') :
    (s.readU64 (base + off)).toNat + delta.toNat < 2 ^ 64 ∧
    s' = s.writeU64 (base + off) (s.readU64 (base + off) + delta) := by
  unfold addU64At at h
  obtain ⟨cur, s1, hl, h1⟩ := bind_ok_elim h
  have ⟨hcur, hs1⟩ := loadU64_ok_pure hl; subst cur; subst s1
  obtain ⟨sum, s2, ha, hs⟩ := bind_ok_elim h1
  have ⟨hsum, hnw, _, hs2⟩ := checkedAdd64_ok_pure ha; subst sum; subst s2
  exact ⟨hnw, storeU64_ok_pure hs⟩

theorem subU64At_ok_pure {base off delta : UInt64} {s s' : SvmState}
    (h : subU64At base off delta s = .ok () s') :
    delta.toNat ≤ (s.readU64 (base + off)).toNat ∧
    s' = s.writeU64 (base + off) (s.readU64 (base + off) - delta) := by
  unfold subU64At at h
  obtain ⟨cur, s1, hl, h1⟩ := bind_ok_elim h
  have ⟨hcur, hs1⟩ := loadU64_ok_pure hl; subst cur; subst s1
  obtain ⟨diff, s2, hsub, hs⟩ := bind_ok_elim h1
  have ⟨hdiff, hle, _, hs2⟩ := checkedSub64_ok_pure hsub; subst diff; subst s2
  exact ⟨hle, storeU64_ok_pure hs⟩

theorem pubkeyEq_ok_pure {a b : Ptr} {r : Bool} {s s' : SvmState}
    (h : pubkeyEq a b s = .ok r s') :
    s' = s ∧ (r = true ↔ readPubkey s a = readPubkey s b) := by
  unfold pubkeyEq at h
  obtain ⟨a0, s1, h1, k1⟩ := bind_ok_elim h; unfold rawLoadU64 at h1; injection h1 with ha0 hs1; subst a0; subst s1
  obtain ⟨b0, s2, h2, k2⟩ := bind_ok_elim k1; unfold rawLoadU64 at h2; injection h2 with hb0 hs2; subst b0; subst s2
  by_cases c0 : (s.readU64 a != s.readU64 b) = true
  · simp only [c0, ↓reduceIte, Pure.pure, SolanaM.pure] at k2
    injection k2 with hr hs; subst r; subst s'
    refine ⟨rfl, ⟨fun h => (by cases h), fun heq => ?_⟩⟩
    unfold readPubkey at heq; injection heq with e0 _ _ _; rw [e0] at c0; simp at c0
  · simp only [c0, Bool.false_eq_true, ↓reduceIte] at k2
    have e0 : s.readU64 a = s.readU64 b := by
      have hbf : (s.readU64 a != s.readU64 b) = false := Bool.eq_false_iff.mpr c0
      simp [bne] at hbf; exact hbf
    obtain ⟨a1, s3, h3, k3⟩ := bind_ok_elim k2; unfold rawLoadU64 at h3; injection h3 with ha1 hs3; subst a1; subst s3
    obtain ⟨b1, s4, h4, k4⟩ := bind_ok_elim k3; unfold rawLoadU64 at h4; injection h4 with hb1 hs4; subst b1; subst s4
    by_cases c1 : (s.readU64 (a + 8) != s.readU64 (b + 8)) = true
    · simp only [c1, ↓reduceIte, Pure.pure, SolanaM.pure] at k4
      injection k4 with hr hs; subst r; subst s'
      refine ⟨rfl, ⟨fun h => (by cases h), fun heq => ?_⟩⟩
      unfold readPubkey at heq; injection heq with _ e1 _ _; rw [e1] at c1; simp at c1
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at k4
      have e1 : s.readU64 (a + 8) = s.readU64 (b + 8) := by
        have hbf : (s.readU64 (a + 8) != s.readU64 (b + 8)) = false := Bool.eq_false_iff.mpr c1
        simp [bne] at hbf; exact hbf
      obtain ⟨a2, s5, h5, k5⟩ := bind_ok_elim k4; unfold rawLoadU64 at h5; injection h5 with ha2 hs5; subst a2; subst s5
      obtain ⟨b2, s6, h6, k6⟩ := bind_ok_elim k5; unfold rawLoadU64 at h6; injection h6 with hb2 hs6; subst b2; subst s6
      by_cases c2 : (s.readU64 (a + 16) != s.readU64 (b + 16)) = true
      · simp only [c2, ↓reduceIte, Pure.pure, SolanaM.pure] at k6
        injection k6 with hr hs; subst r; subst s'
        refine ⟨rfl, ⟨fun h => (by cases h), fun heq => ?_⟩⟩
        unfold readPubkey at heq; injection heq with _ _ e2 _; rw [e2] at c2; simp at c2
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at k6
        have e2 : s.readU64 (a + 16) = s.readU64 (b + 16) := by
          have hbf : (s.readU64 (a + 16) != s.readU64 (b + 16)) = false := Bool.eq_false_iff.mpr c2
          simp [bne] at hbf; exact hbf
        obtain ⟨a3, s7, h7, k7⟩ := bind_ok_elim k6; unfold rawLoadU64 at h7; injection h7 with ha3 hs7; subst a3; subst s7
        obtain ⟨b3, s8, h8, k8⟩ := bind_ok_elim k7; unfold rawLoadU64 at h8; injection h8 with hb3 hs8; subst b3; subst s8
        simp only [Pure.pure, SolanaM.pure] at k8
        injection k8 with hr hs; subst r; subst s'
        refine ⟨rfl, ⟨fun h3 => ?_, fun heq => ?_⟩⟩
        · unfold readPubkey; rw [e0, e1, e2, beq_iff_eq.mp h3]
        · unfold readPubkey at heq; injection heq with _ _ _ e3; exact beq_iff_eq.mpr e3

theorem requireNonDup_ok_pure {acc : AccountView} {s s' : SvmState}
    (h : requireNonDup acc s = .ok () s') : s' = s := by
  unfold requireNonDup rawLoadU8 at h
  obtain ⟨_, s1, hl, hr⟩ := bind_ok_elim h; injection hl with _ hs1; subst s1
  exact (require_ok_elim hr).2

theorem requireSigner_ok_pure {acc : AccountView} {s s' : SvmState}
    (h : requireSigner acc s = .ok () s') :
    s' = s ∧ s.mem (acc + ABI.accIsSignerOffset) ≠ 0 := by
  unfold requireSigner AccountView.isSigner rawLoadU8 at h
  obtain ⟨b, s1, h1, h2⟩ := bind_ok_elim h
  obtain ⟨v, s0, hv, hp⟩ := bind_ok_elim h1
  injection hv with hv' hs0; subst v; subst s0
  simp only [Pure.pure, SolanaM.pure] at hp
  injection hp with hb hs1; subst b; subst s1
  have ⟨hc, hs'⟩ := require_ok_elim h2; subst s'
  refine ⟨rfl, fun h0 => ?_⟩
  unfold SvmState.readU8 at hc; rw [h0] at hc; simp at hc

theorem requireWritable_ok_pure {acc : AccountView} {s s' : SvmState}
    (h : requireWritable acc s = .ok () s') : s' = s := by
  unfold requireWritable AccountView.isWritable rawLoadU8 at h
  obtain ⟨b, s1, h1, h2⟩ := bind_ok_elim h
  obtain ⟨v, s0, hv, hp⟩ := bind_ok_elim h1
  injection hv with _ hs0; subst s0
  simp only [Pure.pure, SolanaM.pure] at hp
  injection hp with _ hs1; subst s1
  exact (require_ok_elim h2).2

theorem requireKeyEq_ok_pure {a b : Ptr} {err : UInt64} {s s' : SvmState}
    (h : requireKeyEq a b err s = .ok () s') :
    s' = s ∧ readPubkey s a = readPubkey s b := by
  unfold requireKeyEq at h
  obtain ⟨r, s1, hp, hr⟩ := bind_ok_elim h
  have ⟨hs1, hiff⟩ := pubkeyEq_ok_pure hp; subst s1
  have ⟨hrc, hs'⟩ := require_ok_elim hr; subst s'
  exact ⟨rfl, hiff.mp hrc⟩

theorem requireKeyNe_ok_pure {a b : Ptr} {err : UInt64} {s s' : SvmState}
    (h : requireKeyNe a b err s = .ok () s') :
    s' = s ∧ readPubkey s a ≠ readPubkey s b := by
  unfold requireKeyNe at h
  obtain ⟨r, s1, hp, hr⟩ := bind_ok_elim h
  have ⟨hs1, hiff⟩ := pubkeyEq_ok_pure hp; subst s1
  have ⟨hrc, hs'⟩ := require_ok_elim hr; subst s'
  refine ⟨rfl, fun heq => ?_⟩
  have hrT := hiff.mpr heq; rw [hrT] at hrc; cases hrc

theorem checkOwnedMagic_ok_pure {acc : AccountView} {progId exactLen : UInt64} {magic : UInt32}
    {s s' : SvmState}
    (h : checkOwnedMagic acc progId exactLen magic s = .ok () s') :
    s' = s ∧
    readPubkey s (AccountView.ownerPtr acc) = readPubkey s progId ∧
    s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
    s.readU32 (AccountView.dataPtr acc) = magic := by
  unfold checkOwnedMagic AccountView.dataLen at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hs1, hOwn⟩ := requireKeyEq_ok_pure h1; subst s1
  obtain ⟨dlen, s2a, hl, k1b⟩ := bind_ok_elim k1
  have ⟨hdlen, hs2a⟩ := rawLoadU64_ok_pure hl; subst dlen; subst s2a
  obtain ⟨_, s2, hr, k2⟩ := bind_ok_elim k1b
  have ⟨hLenB, hs2⟩ := require_ok_elim hr; subst s2
  obtain ⟨mag, s3, hm, hrm⟩ := bind_ok_elim k2
  have ⟨hmag, hs3⟩ := loadU32_ok_pure hm; subst mag; subst s3
  have ⟨hMagB, hs'⟩ := require_ok_elim hrm; subst s'
  refine ⟨rfl, hOwn, beq_iff_eq.mp hLenB, ?_⟩
  have := beq_iff_eq.mp hMagB; rw [UInt64.add_zero] at this; exact this

theorem checkFreshAccount_ok_pure {acc : AccountView} {progId exactLen : UInt64}
    {s s' : SvmState}
    (h : checkFreshAccount acc progId exactLen s = .ok () s') :
    s' = s ∧
    readPubkey s (AccountView.ownerPtr acc) = readPubkey s progId ∧
    s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
    s.readU32 (AccountView.dataPtr acc) = 0 := by
  unfold checkFreshAccount AccountView.dataLen at h
  obtain ⟨_, s0, h0, k0⟩ := bind_ok_elim h; have := requireWritable_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨hs1, hOwn⟩ := requireKeyEq_ok_pure h1; subst s1
  obtain ⟨dlen, s2a, hl, k1b⟩ := bind_ok_elim k1
  have ⟨hdlen, hs2a⟩ := rawLoadU64_ok_pure hl; subst dlen; subst s2a
  obtain ⟨_, s2, hr, k2⟩ := bind_ok_elim k1b
  have ⟨hLenB, hs2⟩ := require_ok_elim hr; subst s2
  obtain ⟨mag, s3, hm, hrm⟩ := bind_ok_elim k2
  have ⟨hmag, hs3⟩ := loadU32_ok_pure hm; subst mag; subst s3
  have ⟨hMagB, hs'⟩ := require_ok_elim hrm; subst s'
  refine ⟨rfl, hOwn, beq_iff_eq.mp hLenB, ?_⟩
  have := beq_iff_eq.mp hMagB; rw [UInt64.add_zero] at this; exact this

theorem percCheckTokenProg_ok_pure {tokProg : AccountView} {s s' : SvmState}
    (h : Program.checkTokenProg tokProg s = .ok () s') :
    s' = s ∧ readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId := by
  unfold Program.checkTokenProg at h
  obtain ⟨w0, s1a, l0, k0⟩ := bind_ok_elim h; have ⟨hw0, hs1a⟩ := loadU64_ok_pure l0; subst w0; subst s1a
  obtain ⟨_, s1, r0, k1⟩ := bind_ok_elim k0; have ⟨hc0, hs1⟩ := require_ok_elim r0; subst s1
  obtain ⟨w1, s2a, l1, k1b⟩ := bind_ok_elim k1; have ⟨hw1, hs2a⟩ := loadU64_ok_pure l1; subst w1; subst s2a
  obtain ⟨_, s2, r1, k2⟩ := bind_ok_elim k1b; have ⟨hc1, hs2⟩ := require_ok_elim r1; subst s2
  obtain ⟨w2, s3a, l2, k2b⟩ := bind_ok_elim k2; have ⟨hw2, hs3a⟩ := loadU64_ok_pure l2; subst w2; subst s3a
  obtain ⟨_, s3, r2, k3⟩ := bind_ok_elim k2b; have ⟨hc2, hs3⟩ := require_ok_elim r2; subst s3
  obtain ⟨w3, s4a, l3, r3⟩ := bind_ok_elim k3; have ⟨hw3, hs4a⟩ := loadU64_ok_pure l3; subst w3; subst s4a
  have ⟨hc3, hs'⟩ := require_ok_elim r3; subst s'
  refine ⟨rfl, ?_⟩
  unfold readPubkey splTokenProgId
  have e0 := beq_iff_eq.mp hc0; rw [UInt64.add_zero] at e0
  rw [e0, beq_iff_eq.mp hc1, beq_iff_eq.mp hc2, beq_iff_eq.mp hc3]

theorem checkDexVaultAndMint_ok_pure {dexData : Ptr} {mint vaultPda tokProg : AccountView}
    {s s' : SvmState}
    (h : checkDexVaultAndMint dexData mint vaultPda tokProg s = .ok () s') :
    s' = s ∧
    readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
    readPubkey s (AccountView.keyPtr mint) = readPubkey s (dexData + DexOff.quoteMint) ∧
    readPubkey s (AccountView.keyPtr vaultPda) = readPubkey s (dexData + DexOff.vaultPda) := by
  unfold checkDexVaultAndMint at h
  obtain ⟨_, s1a, l1, k1a⟩ := bind_ok_elim h; have ⟨_, hs1a⟩ := rawLoadU8_ok_pure l1; subst s1a
  obtain ⟨_, s1, r1, k1⟩ := bind_ok_elim k1a; have ⟨_, hs1⟩ := require_ok_elim r1; subst s1
  obtain ⟨_, s2a, l2, k2a⟩ := bind_ok_elim k1; have ⟨_, hs2a⟩ := rawLoadU8_ok_pure l2; subst s2a
  obtain ⟨_, s2, r2, k2⟩ := bind_ok_elim k2a; have ⟨_, hs2⟩ := require_ok_elim r2; subst s2
  obtain ⟨_, s3a, l3, k3a⟩ := bind_ok_elim k2; have ⟨_, hs3a⟩ := rawLoadU8_ok_pure l3; subst s3a
  obtain ⟨_, s3, r3, k3⟩ := bind_ok_elim k3a; have ⟨_, hs3⟩ := require_ok_elim r3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3
  have ⟨hs4, hTok⟩ := percCheckTokenProg_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4
  have ⟨hs5, hMint⟩ := requireKeyEq_ok_pure h5; subst s5
  have ⟨hs', hVault⟩ := requireKeyEq_ok_pure k5; subst s'
  exact ⟨rfl, hTok, hMint, hVault⟩

theorem pubkeyIsZero_ok_pure {p : Ptr} {r : Bool} {s s' : SvmState}
    (h : pubkeyIsZero p s = .ok r s') : s' = s := by
  unfold pubkeyIsZero at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
  cases k4; rfl

theorem checkSysProg_ok_pure {sysProg : AccountView} {s s' : SvmState}
    (h : Program.checkSysProg sysProg s = .ok () s') : s' = s := by
  unfold Program.checkSysProg at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h
  have hs1 := pubkeyIsZero_ok_pure h1; subst s1
  exact (require_ok_elim k1).2

theorem pubkeyCopy_frame_ok_pure {dst src : Ptr} {s s' : SvmState}
    (hDst : dst.toNat + 32 < 2 ^ 64)
    (h : pubkeyCopy dst src s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
    memEqOutside s.mem s'.mem dst 32 := by
  unfold pubkeyCopy at h
  obtain ⟨w0, s0, l0, k0⟩ := bind_ok_elim h; unfold rawLoadU64 at l0; injection l0 with hw0 hs0; subst w0; subst s0
  obtain ⟨_, s1, w1s, k1⟩ := bind_ok_elim k0; unfold rawStoreU64 at w1s; injection w1s with _ hs1; subst s1
  obtain ⟨w1, s1b, l1, k1b⟩ := bind_ok_elim k1; unfold rawLoadU64 at l1; injection l1 with hw1 hs1b; subst w1; subst s1b
  obtain ⟨_, s2, w2s, k2⟩ := bind_ok_elim k1b; unfold rawStoreU64 at w2s; injection w2s with _ hs2; subst s2
  obtain ⟨w2, s2b, l2, k2b⟩ := bind_ok_elim k2; unfold rawLoadU64 at l2; injection l2 with hw2 hs2b; subst w2; subst s2b
  obtain ⟨_, s3, w3s, k3⟩ := bind_ok_elim k2b; unfold rawStoreU64 at w3s; injection w3s with _ hs3; subst s3
  obtain ⟨w3, s3b, l3, k3b⟩ := bind_ok_elim k3; unfold rawLoadU64 at l3; injection l3 with hw3 hs3b; subst w3; subst s3b
  unfold rawStoreU64 at k3b; injection k3b with _ hs'; subst s'
  have h8  : (8  : UInt64).toNat = 8  := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hd8  := u64_add_toNat_noWrap dst 8  (by omega)
  have hd16 := u64_add_toNat_noWrap dst 16 (by omega)
  have hd24 := u64_add_toNat_noWrap dst 24 (by omega)
  refine ⟨rfl, rfl, rfl, fun a hNot => ?_⟩
  have hna3 : ¬ ((dst + 24).toNat ≤ a.toNat ∧ a.toNat < (dst + 24).toNat + 8) := fun ⟨h1, h2⟩ => hNot ⟨by omega, by omega⟩
  have hna2 : ¬ ((dst + 16).toNat ≤ a.toNat ∧ a.toNat < (dst + 16).toNat + 8) := fun ⟨h1, h2⟩ => hNot ⟨by omega, by omega⟩
  have hna1 : ¬ ((dst + 8).toNat  ≤ a.toNat ∧ a.toNat < (dst + 8).toNat  + 8) := fun ⟨h1, h2⟩ => hNot ⟨by omega, by omega⟩
  have hna0 : ¬ (dst.toNat        ≤ a.toNat ∧ a.toNat < dst.toNat        + 8) := fun ⟨h1, h2⟩ => hNot ⟨by omega, by omega⟩
  rw [mem_writeU64_outside_pure _ (dst + 24) a _ (by omega) hna3,
      mem_writeU64_outside_pure _ (dst + 16) a _ (by omega) hna2,
      mem_writeU64_outside_pure _ (dst + 8)  a _ (by omega) hna1,
      mem_writeU64_outside_pure _ dst        a _ (by omega) hna0]

theorem zeroWordsLoop_ok_pure {base off nWords : UInt64} {s s' : SvmState}
    (hNoWrap : base.toNat + off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (h : zeroWordsLoop base off nWords s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ a : UInt64, ¬ (base.toNat + off.toNat ≤ a.toNat ∧ a.toNat < base.toNat + off.toNat + nWords.toNat * 8) →
      s'.mem a = s.mem a) ∧
    (∀ a : UInt64, base.toNat + off.toNat ≤ a.toNat → a.toNat < base.toNat + off.toNat + nWords.toNat * 8 →
      s'.mem a = 0) := by
  have hGen : ∀ (k : Nat) (off nWords : UInt64) (s s' : SvmState),
      nWords.toNat = k →
      base.toNat + off.toNat + k * 8 < 2 ^ 64 →
      zeroWordsLoop base off nWords s = .ok () s' →
      s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
      (∀ a : UInt64, ¬ (base.toNat + off.toNat ≤ a.toNat ∧ a.toNat < base.toNat + off.toNat + k * 8) →
        s'.mem a = s.mem a) ∧
      (∀ a : UInt64, base.toNat + off.toNat ≤ a.toNat → a.toNat < base.toNat + off.toNat + k * 8 →
        s'.mem a = 0) := by
    intro k
    induction k with
    | zero =>
      intro off nWords s s' hk _ hExec
      rw [zeroWordsLoop] at hExec
      have h0 : nWords == 0 := beq_iff_eq.mpr (u64_eq_of_toNat hk)
      simp only [h0, ↓reduceDIte] at hExec
      cases hExec
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
    | succ k ih =>
      intro off nWords s s' hk hNw hExec
      rw [zeroWordsLoop] at hExec
      have hne : ¬ (nWords == 0) = true := by
        intro hz; have := beq_iff_eq.mp hz; rw [this] at hk; simp at hk
      simp only [hne] at hExec
      obtain ⟨_, s1, hst, hrec⟩ := bind_ok_elim hExec
      have hs1 := storeU64_ok_pure hst; subst s1
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hoff8 : (off + 8).toNat = off.toNat + 8 := u64_add_toNat_noWrap off 8 (by omega)
      have hn1 : (nWords - 1).toNat = k := by
        rw [u64_sub_toNat_noWrap' nWords 1 (by omega), hk, h1]; omega
      have hbo : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap base off (by omega)
      have ⟨hSp, hSl, hCpi, hOut, hZero⟩ := ih (off + 8) (nWords - 1) _ s' hn1 (by omega) hrec
      refine ⟨hSp, hSl, hCpi, ?_, ?_⟩
      · intro a ha
        rw [hOut a (fun ⟨h1, h2⟩ => ha ⟨by omega, by omega⟩)]
        exact mem_writeU64_outside_pure s (base + off) a 0 (by omega) (fun ⟨h1, h2⟩ => ha ⟨by omega, by omega⟩)
      · intro a ha1 ha2
        by_cases hTail : base.toNat + off.toNat + 8 ≤ a.toNat
        · exact hZero a (by omega) (by omega)
        · rw [hOut a (fun ⟨h1, _⟩ => hTail (by omega))]
          exact LeanSVM.CPI.mem_writeU64_zero_inside s (base + off) a (by omega) (by omega) (by omega)
  exact hGen nWords.toNat off nWords s s' rfl hNoWrap h

theorem nextCursor_ok_pure {acc p : Ptr} {s s' : SvmState}
    (h : AccountView.nextCursor acc s = .ok p s') : s' = s := by
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at h
  obtain ⟨dup, s1, h1, k1⟩ := bind_ok_elim h; injection h1 with _ hs1; subst s1
  by_cases hd : (dup == ABI.nonDupMarker) = true
  · simp only [hd, ↓reduceIte] at k1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; injection h2 with _ hs2; subst s2
    cases k2; rfl
  · have hdf : (dup == ABI.nonDupMarker) = false := Bool.eq_false_iff.mpr hd
    simp only [hdf, Bool.false_eq_true, ↓reduceIte] at k1
    cases k1; rfl

theorem resolveDup_ok_pure {acc prevAcc r : AccountView} {prevIdx : UInt8} {err : UInt64}
    {s s' : SvmState}
    (h : AccountView.resolveDup acc prevIdx prevAcc err s = .ok r s') :
    s' = s ∧ (r = acc ∨ r = prevAcc) := by
  unfold AccountView.resolveDup rawLoadU8 at h
  obtain ⟨tag, s1, h1, k1⟩ := bind_ok_elim h; injection h1 with _ hs1; subst s1
  by_cases ht : (tag == ABI.nonDupMarker) = true
  · simp only [ht, ↓reduceIte] at k1
    cases k1; exact ⟨rfl, Or.inl rfl⟩
  · have htf : (tag == ABI.nonDupMarker) = false := Bool.eq_false_iff.mpr ht
    simp only [htf, Bool.false_eq_true, ↓reduceIte] at k1
    obtain ⟨_, s2, hr, hp⟩ := bind_ok_elim k1
    have ⟨_, hs2⟩ := require_ok_elim hr; subst s2
    cases hp; exact ⟨rfl, Or.inr rfl⟩

theorem skipAccounts_ok_pure {cur rem p : UInt64} {s s' : SvmState}
    (h : skipAccounts cur rem s = .ok p s') : s' = s := by
  have hGen : ∀ (k : Nat) (cur rem p : UInt64) (s s' : SvmState),
      rem.toNat = k → skipAccounts cur rem s = .ok p s' → s' = s := by
    intro k; induction k with
    | zero =>
      intro cur rem p s s' hk hExec
      rw [skipAccounts] at hExec
      have h0 : rem = 0 := u64_eq_of_toNat hk
      simp only [h0, ↓reduceDIte] at hExec
      cases hExec; rfl
    | succ k ih =>
      intro cur rem p s s' hk hExec
      rw [skipAccounts] at hExec
      have hne : rem ≠ 0 := fun h0 => by rw [h0] at hk; simp at hk
      simp only [hne] at hExec
      obtain ⟨nxt, s1, hn, hr⟩ := bind_ok_elim hExec
      have hs1 := nextCursor_ok_pure hn; subst s1
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hk' : (rem - 1).toNat = k := by rw [u64_sub_toNat_noWrap' rem 1 (by omega), hk, h1]; omega
      exact ih nxt (rem - 1) p s s' hk' hr
  exact hGen rem.toNat cur rem p s s' rfl h

theorem parseIxOnly_ok_pure {input : Ptr} {res : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr}
    {s s' : SvmState}
    (h : parseIxOnly input s = .ok res s') : s' = s := by
  unfold parseIxOnly numAccounts rawLoadU64 at h
  obtain ⟨n, s1, h1, k1⟩ := bind_ok_elim h; injection h1 with _ hs1; subst s1
  obtain ⟨ixCur, s2, h2, k2⟩ := bind_ok_elim k1
  have hs2 := skipAccounts_ok_pure h2; subst s2
  obtain ⟨ixLen, s3, h3, k3⟩ := bind_ok_elim k2; injection h3 with _ hs3; subst s3
  cases k3; rfl

/-! ===========================================================================
    SECTION 3: `AccMemUnchanged` — UNIVERSAL READ-ONLY / STACK-ONLY FRAME
    =========================================================================== -/

/-- Reflexive & transitive account-memory preservation predicate:
    every byte in the Solana account region (`≥ ACC_MEM_LO = 0x400000000`) is unchanged,
    and `stackSp` only decreases (or stays equal). -/
structure AccMemUnchanged (s s' : SvmState) : Prop where
  memAbove : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s'.mem a = s.mem a
  stackLe  : s'.stackSp.toNat ≤ s.stackSp.toNat
  cpiEq    : s'.cpiHandler = s.cpiHandler

theorem AccMemUnchanged.refl (s : SvmState) : AccMemUnchanged s s :=
  ⟨fun _ _ => rfl, Nat.le_refl _, rfl⟩

theorem AccMemUnchanged.trans {s₁ s₂ s₃ : SvmState}
    (h12 : AccMemUnchanged s₁ s₂) (h23 : AccMemUnchanged s₂ s₃) :
    AccMemUnchanged s₁ s₃ :=
  ⟨fun a ha => (h23.memAbove a ha).trans (h12.memAbove a ha),
   Nat.le_trans h23.stackLe h12.stackLe, h23.cpiEq.trans h12.cpiEq⟩

theorem AccMemUnchanged.of_eq {s s' : SvmState} (h : s' = s) : AccMemUnchanged s s' := by
  subst h; exact .refl _

theorem AccMemUnchanged.readU8_eq {s s' : SvmState} (h : AccMemUnchanged s s') (a : UInt64)
    (ha : ACC_MEM_LO.toNat ≤ a.toNat) : s'.readU8 a = s.readU8 a :=
  h.memAbove a ha

theorem AccMemUnchanged.readU64_eq {s s' : SvmState} (h : AccMemUnchanged s s') (q : UInt64)
    (hqLo : ACC_MEM_LO.toNat ≤ q.toNat) (hqHi : q.toNat + 8 < 2 ^ 64) :
    s'.readU64 q = s.readU64 q :=
  readU64_eq_of_mem_span_pure s' s q hqHi (fun a ha1 _ => h.memAbove a (Nat.le_trans hqLo ha1))

theorem AccMemUnchanged.readPubkey_eq {s s' : SvmState} (h : AccMemUnchanged s s') (p : Ptr)
    (hpLo : ACC_MEM_LO.toNat ≤ p.toNat) (hpHi : p.toNat + 32 < 2 ^ 64) :
    readPubkey s' p = readPubkey s p :=
  readPubkey_eq_of_mem_span_pure s' s p hpHi (fun a ha1 _ => h.memAbove a (Nat.le_trans hpLo ha1))

theorem stackAlloc_ok_accUnchanged {sz p : UInt64} {s s' : SvmState}
    (hSp : ((sz + 7) &&& (18446744073709551608 : UInt64)).toNat ≤ s.stackSp.toNat)
    (h : stackAlloc sz s = .ok p s') :
    AccMemUnchanged s s' ∧ p = s'.stackSp := by
  unfold stackAlloc rawStackAlloc at h
  dsimp only at h
  cases h
  have hSub := u64_sub_toNat_noWrap' s.stackSp ((sz + 7) &&& (18446744073709551608 : UInt64)) hSp
  exact ⟨⟨fun _ _ => rfl, by show (s.stackSp - _).toNat ≤ s.stackSp.toNat; rw [hSub]; omega, rfl⟩, rfl⟩

/-- Any `writeU8`/`writeU64` below `ACC_MEM_LO` (e.g. anywhere in the stack region `≤ STACK_MEM_HI + 4096`)
    trivially preserves `AccMemUnchanged`! -/
theorem writeU64_below_accMemLo_accUnchanged (s : SvmState) (p v : UInt64)
    (hp : p.toNat + 8 ≤ ACC_MEM_LO.toNat) :
    AccMemUnchanged s (s.writeU64 p v) := by
  have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := ACC_MEM_LO.toNat_lt
  refine ⟨fun a ha => ?_, Nat.le_refl _, rfl⟩
  exact mem_writeU64_outside_pure s p a v (by omega) (fun ⟨_, h2⟩ => by omega)

theorem writeU8_below_accMemLo_accUnchanged (s : SvmState) (p : UInt64) (v : UInt8)
    (hp : p.toNat < ACC_MEM_LO.toNat) :
    AccMemUnchanged s (s.writeU8 p v) := by
  refine ⟨fun a ha => ?_, Nat.le_refl _, rfl⟩
  exact mem_writeU8_other s p a v (fun heq => by rw [heq] at ha; omega)

theorem getClockSlot_ok_accUnchanged {slot : UInt64} {s s' : SvmState}
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : getClockSlot s = .ok slot s') :
    AccMemUnchanged s s' ∧ slot = s.slot := by
  unfold getClockSlot at h
  obtain ⟨buf, s1, hAl, k1⟩ := bind_ok_elim h
  have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
  have ⟨hU1, hBufEq⟩ := stackAlloc_ok_accUnchanged (by omega) hAl
  have hSl1 : s1.slot = s.slot := by
    unfold stackAlloc rawStackAlloc at hAl; dsimp only at hAl; cases hAl; rfl
  obtain ⟨rc, s2, hClk, k2⟩ := bind_ok_elim k1
  obtain ⟨_, s3, hReq, k3⟩ := bind_ok_elim k2
  have ⟨hRc0, hs3⟩ := require_ok_elim hReq; subst s3
  have ⟨hSl, hs'⟩ := loadU64_ok_pure k3; subst slot; subst s'
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst rc
  unfold sysGetClock at hClk
  by_cases hb0 : (buf == 0) = true
  · simp only [hb0, ↓reduceIte] at hClk; injection hClk with h01 _; exact absurd h01 (by decide)
  · have hb0f : (buf == 0) = false := Bool.eq_false_iff.mpr hb0
    simp only [hb0f, Bool.false_eq_true, ↓reduceIte] at hClk
    injection hClk with _ hs2; subst s2
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hBufLe : buf.toNat ≤ STACK_MEM_HI.toNat := by rw [hBufEq]; exact Nat.le_trans hU1.stackLe hSp
    have h8  : (8  : UInt64).toNat = 8  := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hb8  := u64_add_toNat_noWrap buf 8  (by omega)
    have hb16 := u64_add_toNat_noWrap buf 16 (by omega)
    have hb24 := u64_add_toNat_noWrap buf 24 (by omega)
    have hb32 := u64_add_toNat_noWrap buf 32 (by omega)
    have hU2 : AccMemUnchanged s1
        ((((s1.writeU64 buf s1.slot).writeU64 (buf + 8) s1.epochStartTimestamp).writeU64
          (buf + 16) s1.epoch).writeU64 (buf + 24) s1.leaderScheduleEpoch |>.writeU64 (buf + 32) s1.unixTimestamp) :=
      (((((writeU64_below_accMemLo_accUnchanged s1 buf _ (by omega)).trans
         (writeU64_below_accMemLo_accUnchanged _ (buf + 8) _ (by omega))).trans
         (writeU64_below_accMemLo_accUnchanged _ (buf + 16) _ (by omega))).trans
         (writeU64_below_accMemLo_accUnchanged _ (buf + 24) _ (by omega))).trans
         (writeU64_below_accMemLo_accUnchanged _ (buf + 32) _ (by omega)))
    refine ⟨hU1.trans hU2, ?_⟩
    rw [UInt64.add_zero]
    rw [readU64_writeU64_disjoint_pure _ (buf + 32) buf _ (by omega) (by omega) (Or.inr (by omega)),
        readU64_writeU64_disjoint_pure _ (buf + 24) buf _ (by omega) (by omega) (Or.inr (by omega)),
        readU64_writeU64_disjoint_pure _ (buf + 16) buf _ (by omega) (by omega) (Or.inr (by omega)),
        readU64_writeU64_disjoint_pure _ (buf + 8)  buf _ (by omega) (by omega) (Or.inr (by omega)),
        readU64_writeU64_same_pure, hSl1]

private theorem bool_rec_step_cpi {p : Prop} {f : false.Reflects p → SolanaM Unit}
    {t : true.Reflects p → SolanaM Unit} {b : Bool} {hr : b.Reflects p} {s s' : SvmState}
    (h : Bool.rec (motive := fun x => x.Reflects p → SolanaM Unit) f t b hr s = .ok () s') :
    (∃ h0, f h0 s = .ok () s') ∨ (∃ h1, t h1 s = .ok () s') := by
  cases b
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr ⟨hr, h⟩

theorem mulDiv64_cpiEq {a b d q : UInt64} {s s' : SvmState}
    (h : mulDiv64 a b d s = .ok q s') : s'.cpiHandler = s.cpiHandler := by
  unfold mulDiv64 at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require] at h
  by_cases hd : (d != 0) = true
  · simp only [hd, ↓reduceIte, SolanaM.pure] at h
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte] at h; cases h; rfl
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hf : a ||| b ≤ 0xFFFFFFFF
      · simp only [hf, ↓reduceIte] at h; cases h; rfl
      · simp only [hf, ↓reduceIte] at h
        unfold stackAlloc rawStackAlloc rawLoadU64 at h
        dsimp only [SolanaM.bind] at h
        generalize hs1 : ({ s with stackSp := s.stackSp - (8 + 7 &&& 18446744073709551608) } : SvmState) = s1 at h
        have hc1 : s1.cpiHandler = s.cpiHandler := by rw [← hs1]
        rw [← hc1]; clear hc1 hs1
        split at h
        · rename_i _ s2 hSlow
          cases h
          generalize hPtr : s.stackSp - (8 + 7 &&& 18446744073709551608) = outBuf at hSlow
          conv at hSlow => lhs; whnf
          rcases bool_rec_step_cpi hSlow with ⟨_, hF⟩ | ⟨_, hT⟩
          · dsimp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, rawStoreU64, SvmState.writeU64] at hF
            split at hF
            · rename_i _ s3 hReq
              split at hReq
              · cases hReq; cases hF; rfl
              · cases hReq
            · cases hF
          · dsimp only [rawStoreU64, SvmState.writeU64] at hT; cases hT; rfl
        · cases h
  · simp only [hd, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

theorem mulDiv64Ceil_cpiEq {a b d q : UInt64} {s s' : SvmState}
    (h : mulDiv64Ceil a b d s = .ok q s') : s'.cpiHandler = s.cpiHandler := by
  unfold mulDiv64Ceil at h
  obtain ⟨_, s0, h0, k0⟩ := bind_ok_elim h; have ⟨_, hs0⟩ := require_ok_elim h0; subst s0
  by_cases hz : (a == 0 || b == 0) = true
  · simp only [hz, ↓reduceIte, Pure.pure, SolanaM.pure] at k0; cases k0; rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at k0
    obtain ⟨q0, s1, h1, k1⟩ := bind_ok_elim k0
    have hc1 := mulDiv64_cpiEq h1
    by_cases hf : a ||| b ≤ 0xFFFFFFFF
    · simp only [hf, ↓reduceIte] at k1
      by_cases hr : ((a * b) % d == 0) = true
      · simp only [hr, ↓reduceIte, Pure.pure, SolanaM.pure] at k1; cases k1; exact hc1
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at k1; have ⟨_, _, _, hs'⟩ := checkedAdd64_ok_pure k1; subst s'; exact hc1
    · simp only [hf, ↓reduceIte] at k1
      by_cases hr : (q0 * d == a * b) = true
      · simp only [hr, ↓reduceIte, Pure.pure, SolanaM.pure] at k1; cases k1; exact hc1
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at k1; have ⟨_, _, _, hs'⟩ := checkedAdd64_ok_pure k1; subst s'; exact hc1

theorem mulDiv64_ok_accUnchanged {a b d q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : mulDiv64 a b d s = .ok q s') :
    AccMemUnchanged s s' ∧ 0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat) / d.toNat := by
  have ⟨hd, hq, hsp, hmem⟩ := mulDiv64_ok_spec a b d q s s' hSpLo h
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h8  : (8 : UInt64).toNat = 8 := rfl
  have hStackLe : s'.stackSp.toNat ≤ s.stackSp.toNat := by
    rcases hsp with heq | heq
    · rw [heq]; exact Nat.le_refl _
    · rw [heq, u64_sub_toNat_noWrap' s.stackSp 8 (by omega)]; omega
  exact ⟨⟨fun x hx => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))), hStackLe, mulDiv64_cpiEq h⟩, hd, hq⟩

theorem mulDiv64Ceil_ok_accUnchanged {a b d q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : mulDiv64Ceil a b d s = .ok q s') :
    AccMemUnchanged s s' ∧ 0 < d.toNat ∧
    q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  have ⟨hd, hq, hsp, hmem⟩ := mulDiv64Ceil_ok_spec a b d q s s' hSpLo h
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h8  : (8 : UInt64).toNat = 8 := rfl
  have hStackLe : s'.stackSp.toNat ≤ s.stackSp.toNat := by
    rcases hsp with heq | heq
    · rw [heq]; exact Nat.le_refl _
    · rw [heq, u64_sub_toNat_noWrap' s.stackSp 8 (by omega)]; omega
  exact ⟨⟨fun x hx => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))), hStackLe, mulDiv64Ceil_cpiEq h⟩, hd, hq⟩

theorem mulDiv64Sat_ok_accUnchanged {a b d q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.mulDiv64Sat a b d s = .ok q s') :
    AccMemUnchanged s s' := by
  unfold Program.mulDiv64Sat at h
  split at h
  · cases h; exact AccMemUnchanged.refl _
  · exact (mulDiv64_ok_accUnchanged hSpLo hSpHi h).1

theorem mulDiv64CeilSat_ok_accUnchanged {a b d q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.mulDiv64CeilSat a b d s = .ok q s') :
    AccMemUnchanged s s' := by
  unfold Program.mulDiv64CeilSat at h
  split at h
  · cases h; exact AccMemUnchanged.refl _
  · obtain ⟨q0, s1, hmd, k1⟩ := bind_ok_elim h
    have ⟨hU1, _, _⟩ := mulDiv64_ok_accUnchanged hSpLo hSpHi hmd
    split at k1
    · cases k1; exact hU1
    · split at k1
      · split at k1 <;> (cases k1; exact hU1)
      · split at k1 <;> (cases k1; exact hU1)

theorem computeMarginReq_ok_accUnchanged {eff markP bps q : UInt64} {s s' : SvmState}
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.computeMarginReq eff markP bps s = .ok q s') :
    AccMemUnchanged s s' := by
  unfold Program.computeMarginReq at h
  split at h
  · cases h; exact AccMemUnchanged.refl _
  · obtain ⟨notl, s1, h1, k1⟩ := bind_ok_elim h
    have ⟨hU1, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) hSpHi h1
    have hsp1 : 8 ≤ s1.stackSp.toNat := by
      have ⟨_, _, hsp, _⟩ := mulDiv64Ceil_ok_spec eff markP POS_SCALE notl s s1 (by omega) h1
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hsp with heq | heq
      · rw [heq]; omega
      · rw [heq, u64_sub_toNat_noWrap' s.stackSp 8 (by omega)]; omega
    have ⟨hU2, _, _⟩ := mulDiv64Ceil_ok_accUnchanged hsp1 (Nat.le_trans hU1.stackLe hSpHi) k1
    exact hU1.trans hU2

theorem computeMarginWithFloor_ok_accUnchanged {eff markP bps fl q : UInt64} {s s' : SvmState}
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.computeMarginWithFloor eff markP bps fl s = .ok q s') :
    AccMemUnchanged s s' := by
  unfold Program.computeMarginWithFloor at h
  split at h
  · cases h; exact AccMemUnchanged.refl _
  · obtain ⟨r, s1, h1, k1⟩ := bind_ok_elim h
    have hU1 := computeMarginReq_ok_accUnchanged hSpLo hSpHi h1
    cases k1
    exact hU1

/-- Stronger stack-bound variant: `mulDiv64` drops `stackSp` by at most `8`. -/
theorem mulDiv64_stack_drop {a b d q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : mulDiv64 a b d s = .ok q s') :
    s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  have ⟨_, _, hsp, _⟩ := mulDiv64_ok_spec a b d q s s' hSpLo h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases hsp with heq | heq
  · rw [heq]; omega
  · rw [heq, u64_sub_toNat_noWrap' s.stackSp 8 (by omega)]; omega

theorem mulDiv64Ceil_stack_drop {a b d q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : mulDiv64Ceil a b d s = .ok q s') :
    s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  have ⟨_, _, hsp, _⟩ := mulDiv64Ceil_ok_spec a b d q s s' hSpLo h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases hsp with heq | heq
  · rw [heq]; omega
  · rw [heq, u64_sub_toNat_noWrap' s.stackSp 8 (by omega)]; omega

theorem legEffectiveQty_ok_accUnchanged {mData lp q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.legEffectiveQty mData lp s = .ok q s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.legEffectiveQty at h
  obtain ⟨side, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU8_ok_pure h1; subst s1
  obtain ⟨rawB, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  split at k2
  · cases k2
    exact ⟨AccMemUnchanged.refl _, by omega⟩
  · obtain ⟨adl, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
    exact ⟨(mulDiv64_ok_accUnchanged hSpLo hSpHi k3).1, mulDiv64_stack_drop hSpLo k3⟩

theorem deriveAdlU64_ok_accUnchanged {oi rawB q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.deriveAdlU64 oi rawB s = .ok q s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.deriveAdlU64 at h
  split at h
  · cases h
    exact ⟨AccMemUnchanged.refl _, by omega⟩
  · exact ⟨(mulDiv64_ok_accUnchanged hSpLo hSpHi h).1, mulDiv64_stack_drop hSpLo h⟩

theorem haircutPayoutU64_ok_accUnchanged {p rPool totPnl q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.haircutPayoutU64 p rPool totPnl s = .ok q s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧
    q.toNat ≤ p.toNat ∧
    (p.toNat ≤ totPnl.toNat → q.toNat ≤ rPool.toNat) := by
  unfold Program.haircutPayoutU64 at h
  split at h
  · cases h
    exact ⟨AccMemUnchanged.refl _, by omega, Nat.zero_le _, fun _ => Nat.zero_le _⟩
  · have ⟨hU, hpos, hq⟩ := mulDiv64_ok_accUnchanged hSpLo hSpHi h
    refine ⟨hU, mulDiv64_stack_drop hSpLo h, ?_, ?_⟩
    · rw [hq]
      by_cases hlt : rPool < totPnl
      · simp only [hlt, ↓reduceIte]
        have hle : rPool.toNat ≤ totPnl.toNat := Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
        exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left p.toNat hle))
          (by rw [Nat.mul_div_cancel _ hpos]; exact Nat.le_refl _)
      · simp only [hlt, ↓reduceIte]
        rw [Nat.mul_div_cancel _ hpos]; exact Nat.le_refl _
    · intro hpt; rw [hq]
      by_cases hlt : rPool < totPnl
      · simp only [hlt, ↓reduceIte]
        exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right rPool.toNat hpt))
          (by rw [Nat.mul_comm totPnl.toNat rPool.toNat, Nat.mul_div_cancel _ hpos]; exact Nat.le_refl _)
      · simp only [hlt, ↓reduceIte]
        rw [Nat.mul_div_cancel _ hpos]
        have hge : totPnl.toNat ≤ rPool.toNat := Nat.le_of_not_lt (fun h1 => hlt (UInt64.lt_iff_toNat_lt.mpr h1))
        omega

theorem proportionalRawRedU64_ok_accUnchanged {qty rawLeg rawSide oiSide q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok q s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.proportionalRawRedU64 at h
  split at h
  · cases h
    exact ⟨AccMemUnchanged.refl _, by omega⟩
  · split at h
    · cases h
      exact ⟨AccMemUnchanged.refl _, by omega⟩
    · obtain ⟨c, s1, h1, k1⟩ := bind_ok_elim h
      have ⟨hU1, _, _⟩ := mulDiv64Ceil_ok_accUnchanged hSpLo hSpHi h1
      cases k1
      exact ⟨hU1, mulDiv64Ceil_stack_drop hSpLo h1⟩

theorem postAdlRawAddU64_ok_accUnchanged {qty oiSide rawSide q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.postAdlRawAddU64 qty oiSide rawSide s = .ok q s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.postAdlRawAddU64 at h
  split at h
  · cases h
    exact ⟨AccMemUnchanged.refl _, by omega⟩
  · obtain ⟨_, s1, hr, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := require_ok_elim hr; subst s1
    split at k1
    · cases k1
      exact ⟨AccMemUnchanged.refl _, by omega⟩
    · obtain ⟨r, s2, h2, k2⟩ := bind_ok_elim k1
      have ⟨hU2, _, _⟩ := mulDiv64Ceil_ok_accUnchanged hSpLo hSpHi h2
      cases k2
      exact ⟨hU2, mulDiv64Ceil_stack_drop hSpLo h2⟩

theorem proportionalOiForRawU64_ok_accUnchanged {rawClose oiSide rawSide q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.proportionalOiForRawU64 rawClose oiSide rawSide s = .ok q s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.proportionalOiForRawU64 at h
  split at h
  · cases h
    exact ⟨AccMemUnchanged.refl _, by omega⟩
  · split at h
    · cases h
      exact ⟨AccMemUnchanged.refl _, by omega⟩
    · obtain ⟨c, s1, h1, k1⟩ := bind_ok_elim h
      have ⟨hU1, _, _⟩ := mulDiv64Ceil_ok_accUnchanged hSpLo hSpHi h1
      cases k1
      exact ⟨hU1, mulDiv64Ceil_stack_drop hSpLo h1⟩

theorem findLegLoop_ok_pure (pflData mid idx : UInt64) {r : UInt64} {s s' : SvmState}
    (h : Program.findLegLoop pflData mid idx s = .ok r s') : s' = s := by
  unfold Program.findLegLoop at h
  split at h
  · cases h; rfl
  · next hne =>
    have _hDec : (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat := by
      have hlt : idx.toNat < MAX_LEGS.toNat :=
        Nat.lt_of_not_ge (fun hge => hne (UInt64.le_iff_toNat_le.mpr hge))
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hmax : MAX_LEGS.toNat = 8 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := by
        rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
      omega
    obtain ⟨act, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU8_ok_pure h1; subst s1
    split at k1
    · obtain ⟨lmid, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
      split at k2
      · cases k2; rfl
      · exact findLegLoop_ok_pure pflData mid (idx + 1) k2
    · exact findLegLoop_ok_pure pflData mid (idx + 1) k1
termination_by (MAX_LEGS - idx).toNat
decreasing_by all_goals exact _hDec

theorem findEmptySlotLoop_ok_pure (pflData idx : UInt64) {r : UInt64} {s s' : SvmState}
    (h : Program.findEmptySlotLoop pflData idx s = .ok r s') : s' = s := by
  unfold Program.findEmptySlotLoop at h
  split at h
  · cases h; rfl
  · next hne =>
    have _hDec : (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat := by
      have hlt : idx.toNat < MAX_LEGS.toNat :=
        Nat.lt_of_not_ge (fun hge => hne (UInt64.le_iff_toNat_le.mpr hge))
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hmax : MAX_LEGS.toNat = 8 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := by
        rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
      omega
    obtain ⟨act, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU8_ok_pure h1; subst s1
    split at k1
    · cases k1; rfl
    · exact findEmptySlotLoop_ok_pure pflData (idx + 1) k1
termination_by (MAX_LEGS - idx).toNat
decreasing_by exact _hDec

theorem legCloseCapU64_ok_accUnchanged {mData pflData mid : UInt64} {side : UInt8} {q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.legCloseCapU64 mData pflData mid side s = .ok q s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - 8 ≤ s'.stackSp.toNat := by
  unfold Program.legCloseCapU64 at h
  obtain ⟨slot, s1, h1, k1⟩ := bind_ok_elim h; rw [findLegLoop_ok_pure _ _ _ h1] at k1
  split at k1
  · cases k1; exact ⟨AccMemUnchanged.refl _, by omega⟩
  · obtain ⟨sd, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
    split at k2
    · cases k2; exact ⟨AccMemUnchanged.refl _, by omega⟩
    · obtain ⟨rL, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
      split at k3
      · cases k3; exact ⟨AccMemUnchanged.refl _, by omega⟩
      · obtain ⟨oiS, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
        obtain ⟨rawS, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
        split at k5
        · cases k5; exact ⟨AccMemUnchanged.refl _, by omega⟩
        · split at k5
          · cases k5; exact ⟨AccMemUnchanged.refl _, by omega⟩
          · obtain ⟨cq, s6, h6, k6⟩ := bind_ok_elim k5
            have ⟨hU6, _, _⟩ := mulDiv64Ceil_ok_accUnchanged hSpLo hSpHi h6
            cases k6
            exact ⟨hU6, mulDiv64Ceil_stack_drop hSpLo h6⟩

theorem findMktInArrLoop_ok_pure (mktArr lpKey i count : UInt64) {r : UInt64} {s s' : SvmState}
    (h : Program.findMktInArrLoop mktArr lpKey i count s = .ok r s') : s' = s := by
  unfold Program.findMktInArrLoop at h
  split at h
  · next hlt =>
    have _hDec : count.toNat - (i + 1).toNat < count.toNat - i.toNat := by
      have hlt' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hadd : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
      omega
    obtain ⟨m, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    obtain ⟨eq, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := pubkeyEq_ok_pure h2; subst s2
    split at k2
    · cases k2; rfl
    · exact findMktInArrLoop_ok_pure mktArr lpKey (i + 1) count k2
  · cases h; rfl
termination_by (count.toNat - i.toNat)
decreasing_by exact _hDec

theorem findMktInTrailLoop_ok_pure (cur lpKey rem : UInt64) {r : UInt64} {s s' : SvmState}
    (h : Program.findMktInTrailLoop cur lpKey rem s = .ok r s') : s' = s := by
  unfold Program.findMktInTrailLoop at h
  split at h
  · next hgt =>
    have _hDec : (rem - 1).toNat < rem.toNat := by
      have hpos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hgt
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
    obtain ⟨b, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := rawLoadU8_ok_pure h1; subst s1
    split at k1
    · obtain ⟨eq, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := pubkeyEq_ok_pure h2; subst s2
      split at k2
      · cases k2; rfl
      · obtain ⟨nxt, s3, h3, k3⟩ := bind_ok_elim k2; rw [nextCursor_ok_pure h3] at k3
        exact findMktInTrailLoop_ok_pure nxt lpKey (rem - 1) k3
    · obtain ⟨nxt, s3, h3, k3⟩ := bind_ok_elim k1; rw [nextCursor_ok_pure h3] at k3
      exact findMktInTrailLoop_ok_pure nxt lpKey (rem - 1) k3
  · cases h; rfl
termination_by rem.toNat
decreasing_by all_goals exact _hDec

theorem verifyLegFreshAgainstMkt_ok_accUnchanged {pflData lp mkt progId curSlot : UInt64}
    {reqL : Bool} {s s' : SvmState}
    (hSpLo : 32 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot reqL s = .ok () s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := by
  unfold Program.verifyLegFreshAgainstMkt at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := requireKeyEq_ok_pure h1; subst s1
  obtain ⟨dl, s2, h2, k2⟩ := bind_ok_elim k1; unfold AccountView.dataLen at h2
  have ⟨_, hs2⟩ := rawLoadU64_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := require_ok_elim h3; subst s3
  obtain ⟨mg, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU32_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := require_ok_elim h5; subst s5
  obtain ⟨side, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := loadU8_ok_pure h6; subst s6
  obtain ⟨kS, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := loadU64_ok_pure h7; subst s7
  obtain ⟨eK, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := loadU64_ok_pure h8; subst s8
  obtain ⟨bk, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := loadU8_ok_pure h9; subst s9
  split at k9
  · obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := require_ok_elim h10; subst s10
    obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hs11⟩ := require_ok_elim h11; subst s11
    obtain ⟨lo, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, hs12⟩ := loadU64_ok_pure h12; subst s12
    obtain ⟨po, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, hs13⟩ := loadU8_ok_pure h13; subst s13
    obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, hs14⟩ := require_ok_elim h14; subst s14
    obtain ⟨rawB, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, hs15⟩ := loadU64_ok_pure h15; subst s15
    obtain ⟨adl, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, hs16⟩ := loadU64_ok_pure h16; subst s16
    obtain ⟨mp, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨_, hs17⟩ := loadU64_ok_pure h17; subst s17
    obtain ⟨mmb, s18, h18, k18⟩ := bind_ok_elim k17; have ⟨_, hs18⟩ := loadU64_ok_pure h18; subst s18
    obtain ⟨minm, s19, h19, k19⟩ := bind_ok_elim k18; have ⟨_, hs19⟩ := loadU64_ok_pure h19; subst s19
    obtain ⟨effR, s20, h20, k20⟩ := bind_ok_elim k19
    have ⟨hU20, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSpHi h20
    have hsp20 := mulDiv64_stack_drop (by omega) h20
    obtain ⟨expMm, s21, h21, k21⟩ := bind_ok_elim k20
    have ⟨hU21, hsp21⟩ : AccMemUnchanged s20 s21 ∧ s20.stackSp.toNat - 16 ≤ s21.stackSp.toNat := by
      unfold Program.computeMarginWithFloor at h21
      split at h21
      · cases h21; exact ⟨AccMemUnchanged.refl _, by omega⟩
      · obtain ⟨r, s20a, h20a, k20a⟩ := bind_ok_elim h21
        cases k20a
        unfold Program.computeMarginReq at h20a
        split at h20a
        · cases h20a; exact ⟨AccMemUnchanged.refl _, by omega⟩
        · obtain ⟨nt, s20b, h20b, k20b⟩ := bind_ok_elim h20a
          have ⟨hUb, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans hU20.stackLe hSpHi) h20b
          have hspb := mulDiv64Ceil_stack_drop (by omega) h20b
          have ⟨hUc, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) (Nat.le_trans (hU20.trans hUb).stackLe hSpHi) k20b
          have hspc := mulDiv64Ceil_stack_drop (by omega) k20b
          exact ⟨hUb.trans hUc, by omega⟩
    obtain ⟨cm, s22, h22, k22⟩ := bind_ok_elim k21; have ⟨_, hs22⟩ := loadU64_ok_pure h22; subst s22
    have ⟨_, hs'⟩ := require_ok_elim k22; subst s'
    exact ⟨hU20.trans hU21, by omega⟩
  · obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := require_ok_elim h10; subst s10
    obtain ⟨rawB, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hs11⟩ := loadU64_ok_pure h11; subst s11
    obtain ⟨loss, s12, h12, k12⟩ := bind_ok_elim k11
    have ⟨hU12, hsp12⟩ : AccMemUnchanged s s12 ∧ s.stackSp.toNat - 8 ≤ s12.stackSp.toNat := by
      unfold Program.mulDiv64CeilSat at h12
      split at h12
      · cases h12; exact ⟨AccMemUnchanged.refl _, by omega⟩
      · obtain ⟨q0, s11a, h11a, k11a⟩ := bind_ok_elim h12
        have ⟨hUa, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSpHi h11a
        have hspa := mulDiv64_stack_drop (by omega) h11a
        split at k11a
        · cases k11a; exact ⟨hUa, hspa⟩
        · split at k11a
          · split at k11a <;> (cases k11a; exact ⟨hUa, hspa⟩)
          · split at k11a <;> (cases k11a; exact ⟨hUa, hspa⟩)
    obtain ⟨pp, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, hs13⟩ := loadU64_ok_pure h13; subst s13
    obtain ⟨cap, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, hs14⟩ := loadU64_ok_pure h14; subst s14
    obtain ⟨a1, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, _, _, hs15⟩ := checkedAdd64_ok_pure h15; subst s15
    obtain ⟨lk, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, hs16⟩ := loadU64_ok_pure h16; subst s16
    obtain ⟨at_, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨_, _, _, hs17⟩ := checkedAdd64_ok_pure h17; subst s17
    have ⟨_, hs'⟩ := require_ok_elim k17; subst s'
    exact ⟨hU12, by omega⟩

theorem verifyLegMktFresh_ok_accUnchanged {pflData lp freshCtx curSlot : UInt64}
    {reqL : Bool} {s s' : SvmState}
    (hSpLo : 32 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.verifyLegMktFresh pflData lp freshCtx curSlot reqL s = .ok () s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := by
  unfold Program.verifyLegMktFresh at h
  obtain ⟨pId, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨mArr, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  obtain ⟨nArr, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
  obtain ⟨tSt, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := loadU64_ok_pure h4; subst s4
  obtain ⟨tCnt, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  have hStep : ∀ mF : UInt64,
      (do
        SolanaM.require (mF != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mF pId curSlot reqL) s = .ok () s' →
      AccMemUnchanged s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := by
    intro mF hS
    obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim hS; have ⟨_, hs8⟩ := require_ok_elim h8; subst s8
    exact verifyLegFreshAgainstMkt_ok_accUnchanged hSpLo hSpHi k8
  have hCont : ∀ m1 : UInt64,
      (if (m1 != 0) = true then do
        let mFound ← pure m1
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mFound pId curSlot reqL
      else if tCnt > 0 then do
        let mFound ← Program.findMktInTrailLoop tSt (lp + LegOff.market) tCnt
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mFound pId curSlot reqL
      else do
        let mFound ← pure 0
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mFound pId curSlot reqL) s = .ok () s' →
      AccMemUnchanged s s' ∧ s.stackSp.toNat - 24 ≤ s'.stackSp.toNat := by
    intro m1 hC
    split at hC
    · exact hStep m1 hC
    · split at hC
      · obtain ⟨mF, s7, h7, k7⟩ := bind_ok_elim hC; rw [findMktInTrailLoop_ok_pure _ _ _ h7] at k7
        exact hStep mF k7
      · exact hStep 0 hC
  dsimp only at k5
  split at k5
  · obtain ⟨m1, s6, h6, k6⟩ := bind_ok_elim k5; rw [findMktInArrLoop_ok_pure _ _ _ _ h6] at k6
    exact hCont m1 k6
  · obtain ⟨m1, s6, h6, k6⟩ := bind_ok_elim k5; cases h6
    exact hCont 0 k6

theorem checkAllLegsFreshLoop_ok_accUnchanged (pflData freshCtx curSlot idx : UInt64)
    (reqL : Bool) {s s' : SvmState}
    (hSpLo : (MAX_LEGS - idx).toNat * 24 + 8 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx reqL s = .ok () s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - (MAX_LEGS - idx).toNat * 24 ≤ s'.stackSp.toNat := by
  unfold Program.checkAllLegsFreshLoop at h
  split at h
  · cases h
    exact ⟨AccMemUnchanged.refl _, by omega⟩
  · next hne =>
    have hlt : idx.toNat < MAX_LEGS.toNat :=
      Nat.lt_of_not_ge (fun hge => hne (UInt64.le_iff_toNat_le.mpr hge))
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hmax : MAX_LEGS.toNat = 8 := rfl
    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
    have hsub : (MAX_LEGS - idx).toNat = 8 - idx.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax]
    have hsub1 : (MAX_LEGS - (idx + 1)).toNat = 8 - (idx.toNat + 1) := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax, hadd]
    have _hDec : (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat := by omega
    obtain ⟨act, s1, h1', k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU8_ok_pure h1'; subst s1
    split at k1
    · obtain ⟨side, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU8_ok_pure h2; subst s2
      split at k2
      · obtain ⟨rSl, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
        obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := require_ok_elim h4; subst s4
        have hAfterReq :
            (if (freshCtx != 0) = true then do
               Program.verifyLegMktFresh pflData (Program.legPtrAt pflData idx) freshCtx curSlot reqL
               Program.checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) reqL
             else Program.checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) reqL) s = .ok () s' →
            AccMemUnchanged s s' ∧ s.stackSp.toNat - (MAX_LEGS - idx).toNat * 24 ≤ s'.stackSp.toNat := by
          intro hA
          split at hA
          · obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim hA
            have ⟨hU6, hsp6⟩ := verifyLegMktFresh_ok_accUnchanged (by omega) hSpHi h6
            have ⟨hU7, hsp7⟩ := checkAllLegsFreshLoop_ok_accUnchanged pflData freshCtx curSlot (idx + 1) reqL
              (by omega) (Nat.le_trans hU6.stackLe hSpHi) k6
            exact ⟨hU6.trans hU7, by omega⟩
          · have ⟨hU7, hsp7⟩ := checkAllLegsFreshLoop_ok_accUnchanged pflData freshCtx curSlot (idx + 1) reqL
              (by omega) hSpHi hA
            exact ⟨hU7, by omega⟩
        dsimp only at k4
        split at k4
        · obtain ⟨_, s4a, h4a, k4a⟩ := bind_ok_elim k4; have ⟨_, hs4a⟩ := loadU8_ok_pure h4a; subst s4a
          obtain ⟨_, s4b, h4b, k4b⟩ := bind_ok_elim k4a; have ⟨_, hs4b⟩ := loadU64_ok_pure h4b; subst s4b
          obtain ⟨_, s4c, h4c, k4c⟩ := bind_ok_elim k4b; have ⟨_, hs4c⟩ := loadU64_ok_pure h4c; subst s4c
          obtain ⟨_, s4d, h4d, k4d⟩ := bind_ok_elim k4c; have ⟨_, hs4d⟩ := require_ok_elim h4d; subst s4d
          exact hAfterReq k4d
        · exact hAfterReq k4
      · have ⟨hU7, hsp7⟩ := checkAllLegsFreshLoop_ok_accUnchanged pflData freshCtx curSlot (idx + 1) reqL
          (by omega) hSpHi k2
        exact ⟨hU7, by omega⟩
    · have ⟨hU7, hsp7⟩ := checkAllLegsFreshLoop_ok_accUnchanged pflData freshCtx curSlot (idx + 1) reqL
        (by omega) hSpHi k1
      exact ⟨hU7, by omega⟩
termination_by (MAX_LEGS - idx).toNat
decreasing_by all_goals exact _hDec

theorem requirePortfolioIm_ok_accUnchanged {pflData freshCtx curSlot : UInt64} {s s' : SvmState}
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.requirePortfolioIm pflData freshCtx curSlot s = .ok () s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - 192 ≤ s'.stackSp.toNat := by
  unfold Program.requirePortfolioIm at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h
  have hmax : (MAX_LEGS - 0).toNat = 8 := rfl
  have ⟨hU1, hsp1⟩ := checkAllLegsFreshLoop_ok_accUnchanged pflData freshCtx curSlot 0 true (by omega) hSpHi h1
  obtain ⟨c1, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  obtain ⟨c2, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := loadU64_ok_pure h3; subst s3
  obtain ⟨tot, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, _, _, hs4⟩ := checkedAdd64_ok_pure h4; subst s4
  obtain ⟨tim, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := loadU64_ok_pure h5; subst s5
  have ⟨_, hs'⟩ := require_ok_elim k5; subst s'
  exact ⟨hU1, by omega⟩

theorem checkOracleFresh_ok_pure {mData curSlot : UInt64} {s s' : SvmState}
    (h : Program.checkOracleFresh mData curSlot s = .ok () s') : s' = s := by
  unfold Program.checkOracleFresh at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  exact (require_ok_elim k2).2

theorem checkFundingCfg_ok_pure {a b c d : UInt64} {s s' : SvmState}
    (h : Program.checkFundingCfg a b c d s = .ok () s') : s' = s := by
  unfold Program.checkFundingCfg at h
  split at h
  · exact (require_ok_elim h).2
  · cases h; rfl

theorem computeBuiltInFunding_ok_accUnchanged {cfg prem oldP remB dt : UInt64}
    {res : UInt8 × UInt64 × UInt64} {s s' : SvmState}
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.computeBuiltInFunding cfg prem oldP remB dt s = .ok res s') :
    AccMemUnchanged s s' ∧ s.stackSp.toNat - 16 ≤ s'.stackSp.toNat := by
  -- Use a tiny generic combinator lemma so Lean NEVER expands the 15 pure arithmetic lets!
  have hRun : ∀ (c1 : Bool) (m1 : SolanaM UInt64) (f1 : UInt64 → UInt64) (fSign : UInt8)
      (c2 : Bool) (c3 : Prop) [Decidable c3] (m2a m2b : SolanaM UInt64) (g2a g2b : UInt64 → UInt64),
      (∀ v s1, m1 s = .ok v s1 → AccMemUnchanged s s1 ∧ s.stackSp.toNat - 8 ≤ s1.stackSp.toNat) →
      (∀ s1, AccMemUnchanged s s1 → s.stackSp.toNat - 8 ≤ s1.stackSp.toNat →
        ∀ v s2, m2a s1 = .ok v s2 → AccMemUnchanged s1 s2 ∧ s1.stackSp.toNat - 8 ≤ s2.stackSp.toNat) →
      (∀ s1, AccMemUnchanged s s1 → s.stackSp.toNat - 8 ≤ s1.stackSp.toNat →
        ∀ v s2, m2b s1 = .ok v s2 → AccMemUnchanged s1 s2 ∧ s1.stackSp.toNat - 8 ≤ s2.stackSp.toNat) →
      (do
        let rawF ← if c1 then pure 0 else m1
        let fundE6 := f1 rawF
        let nextP ←
          if c2 then pure PREM_ZERO
          else if c3 then do let d ← m2a; pure (g2a d)
          else do let d ← m2b; pure (g2b d)
        pure (fSign, fundE6, nextP)) s = .ok res s' →
      AccMemUnchanged s s' ∧ s.stackSp.toNat - 16 ≤ s'.stackSp.toNat := by
    intro c1 m1 f1 fSign c2 c3 _ m2a m2b g2a g2b hm1 hm2a hm2b hExec
    have hAfter1 : ∀ (s1 : SvmState) (rawF : UInt64),
        AccMemUnchanged s s1 → s.stackSp.toNat - 8 ≤ s1.stackSp.toNat →
        (if c2 = true then do
            let nextP ← pure PREM_ZERO; pure (fSign, f1 rawF, nextP)
          else if c3 then do
            let d ← m2a; let nextP ← pure (g2a d); pure (fSign, f1 rawF, nextP)
          else do
            let d ← m2b; let nextP ← pure (g2b d); pure (fSign, f1 rawF, nextP)) s1 = .ok res s' →
        AccMemUnchanged s s' ∧ s.stackSp.toNat - 16 ≤ s'.stackSp.toNat := by
      intro s1 rawF hU1 hsp1 h2
      cases c2 with
      | true => simp only [↓reduceIte] at h2; cases h2; exact ⟨hU1, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        by_cases hc3 : c3
        · simp only [hc3, ↓reduceIte] at h2
          obtain ⟨d, s2, hd, kd⟩ := bind_ok_elim h2
          have ⟨hU2, hsp2⟩ := hm2a s1 hU1 hsp1 d s2 hd
          cases kd; exact ⟨hU1.trans hU2, by omega⟩
        · simp only [hc3, ↓reduceIte] at h2
          obtain ⟨d, s2, hd, kd⟩ := bind_ok_elim h2
          have ⟨hU2, hsp2⟩ := hm2b s1 hU1 hsp1 d s2 hd
          cases kd; exact ⟨hU1.trans hU2, by omega⟩
    cases c1 with
    | true =>
      simp only [↓reduceIte] at hExec
      obtain ⟨rf, s1, h1, k1⟩ := bind_ok_elim hExec; cases h1
      exact hAfter1 s 0 (AccMemUnchanged.refl _) (by omega) k1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hExec
      obtain ⟨rf, s1, h1, k1⟩ := bind_ok_elim hExec
      have ⟨hU1, hsp1⟩ := hm1 rf s1 h1
      exact hAfter1 s1 rf hU1 hsp1 k1
  unfold Program.computeBuiltInFunding at h
  exact hRun _ _ _ _ _ _ _ _ _ _
    (fun _ _ hm => ⟨(mulDiv64_ok_accUnchanged (by omega) hSpHi hm).1, mulDiv64_stack_drop (by omega) hm⟩)
    (fun _ hU1 hsp1 _ _ hm => ⟨(mulDiv64_ok_accUnchanged (by omega) (Nat.le_trans hU1.stackLe hSpHi) hm).1,
      mulDiv64_stack_drop (by omega) hm⟩)
    (fun _ hU1 hsp1 _ _ hm => ⟨(mulDiv64_ok_accUnchanged (by omega) (Nat.le_trans hU1.stackLe hSpHi) hm).1,
      mulDiv64_stack_drop (by omega) hm⟩)
    h

theorem checkDistinctMarketIdLoop_ok_pure (mktArr mid j count : UInt64) {s s' : SvmState}
    (h : Program.checkDistinctMarketIdLoop mktArr mid j count s = .ok () s') : s' = s := by
  unfold Program.checkDistinctMarketIdLoop at h
  split at h
  · next hlt =>
    have _hDec : count.toNat - (j + 1).toNat < count.toNat - j.toNat := by
      have hlt' : j.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hadd : (j + 1).toNat = j.toNat + 1 := by
        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
      omega
    obtain ⟨pm, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
    obtain ⟨pmid, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
    obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := require_ok_elim h3; subst s3
    exact checkDistinctMarketIdLoop_ok_pure mktArr mid (j + 1) count k3
  · cases h; rfl
termination_by (count.toNat - j.toNat)
decreasing_by exact _hDec

theorem validateMatcherHeader_ok_pure {mcData reqSeq : UInt64} {s s' : SvmState}
    (h : Program.validateMatcherHeader mcData reqSeq s = .ok () s') :
    s' = s ∧ s.readU32 (mcData + 0) = MAGIC_MRET ∧ s.readU32 (mcData + 4) = 0 ∧
    s.readU64 (mcData + 8) = reqSeq := by
  unfold Program.validateMatcherHeader at h
  obtain ⟨m, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hm, hs1⟩ := loadU32_ok_pure h1; subst s1
  obtain ⟨st, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hst, hs2⟩ := loadU32_ok_pure h2; subst s2
  obtain ⟨sq, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hsq, hs3⟩ := loadU64_ok_pure h3; subst s3
  have ⟨hreq, hs'⟩ := require_ok_elim k3; subst s'
  simp only [Bool.and_eq_true, beq_iff_eq] at hreq
  exact ⟨rfl, by rw [← hm]; exact hreq.1.1, by rw [← hst]; exact hreq.1.2, by rw [← hsq]; exact hreq.2⟩

theorem validateMatcherLeg_ok_pure {legRetPtr maxQty limitPrice : UInt64} {takerIsBuying : UInt8}
    {res : UInt64 × UInt64} {s s' : SvmState}
    (h : Program.validateMatcherLeg legRetPtr maxQty limitPrice takerIsBuying s = .ok res s') :
    s' = s ∧
    0 < res.1.toNat ∧ res.1 ≤ MAX_PRICE ∧ 0 < res.2.toNat ∧ res.2 ≤ maxQty ∧
    (limitPrice ≠ 0 →
      (takerIsBuying ≠ 0 → res.1 ≤ limitPrice) ∧
      (takerIsBuying = 0 → res.1 ≥ limitPrice)) := by
  unfold Program.validateMatcherLeg at h
  obtain ⟨ep, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := loadU64_ok_pure h1; subst s1
  obtain ⟨fq, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := loadU64_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hreq, hs3⟩ := require_ok_elim h3; subst s3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq
  have hepPos : 0 < ep.toNat := UInt64.lt_iff_toNat_lt.mp hreq.1.1.1
  have hfqPos : 0 < fq.toNat := UInt64.lt_iff_toNat_lt.mp hreq.1.2
  by_cases hlim : (limitPrice != 0) = true
  · simp only [hlim, ↓reduceIte] at k3
    by_cases htb : (takerIsBuying != 0) = true
    · simp only [htb, ↓reduceIte] at k3
      obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hreq4, hs4⟩ := require_ok_elim h4; subst s4
      cases k4
      simp only [decide_eq_true_eq] at hreq4
      exact ⟨rfl, hepPos, hreq.1.1.2, hfqPos, hreq.2, fun _ =>
        ⟨fun _ => hreq4, fun h0 => absurd h0 (bne_iff_ne.mp htb)⟩⟩
    · simp only [htb, Bool.false_eq_true, ↓reduceIte] at k3
      obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hreq4, hs4⟩ := require_ok_elim h4; subst s4
      cases k4
      simp only [decide_eq_true_eq] at hreq4
      have htb0 : takerIsBuying = 0 := by
        cases h : (takerIsBuying == 0)
        · exfalso; apply htb; simp [bne, h]
        · exact beq_iff_eq.mp h
      exact ⟨rfl, hepPos, hreq.1.1.2, hfqPos, hreq.2, fun _ =>
        ⟨fun hne => absurd htb0 hne, fun _ => hreq4⟩⟩
  · simp only [hlim, Bool.false_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure] at k3
    injection k3 with hres hs'; subst res; subst s'
    have hlim0 : limitPrice = 0 := by
      cases h : (limitPrice == 0)
      · exfalso; apply hlim; simp [bne, h]
      · exact beq_iff_eq.mp h
    exact ⟨rfl, hepPos, hreq.1.1.2, hfqPos, hreq.2, fun hne => absurd hlim0 hne⟩

theorem loadOptU8_ok_pure {p l off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : Program.loadOptU8 p l off s = .ok v s') : s' = s := by
  unfold Program.loadOptU8 at h
  split at h
  · exact (loadU8_ok_pure h).2
  · cases h; rfl

theorem loadOptU64_ok_pure {p l off : UInt64} {v : UInt64} {s s' : SvmState}
    (h : Program.loadOptU64 p l off s = .ok v s') : s' = s := by
  unfold Program.loadOptU64 at h
  split at h
  · exact (loadU64_ok_pure h).2
  · cases h; rfl

theorem loadOptRewardBps_ok_pure {p l : UInt64} {v : UInt64} {s s' : SvmState}
    (h : Program.loadOptRewardBps p l s = .ok v s') : s' = s := by
  unfold Program.loadOptRewardBps at h
  split at h
  · exact (loadU64_ok_pure h).2
  · cases h; rfl

/-! ### Pure `parse*` & `parseStrict*` State-Preservation Lemmas -/

theorem parse2_ok_pure {input : Ptr} {res : AccountView × AccountView × LeanSVM.ByteSlice × Ptr} {s s' : SvmState}
    (h : parse2 input s = .ok res s') : s' = s := by
  unfold parse2 numAccounts at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := require_ok_elim h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [nextCursor_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [nextCursor_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [skipAccounts_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, hs6⟩ := rawLoadU64_ok_pure h6; subst s6
  cases k6; rfl

theorem parse3_ok_pure {input : Ptr} {res : AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr} {s s' : SvmState}
    (h : parse3 input s = .ok res s') : s' = s := by
  unfold parse3 numAccounts at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := require_ok_elim h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [nextCursor_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [nextCursor_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [nextCursor_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [skipAccounts_ok_pure h6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := rawLoadU64_ok_pure h7; subst s7
  cases k7; rfl

theorem parse4_ok_pure {input : Ptr} {res : AccountView × AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr}
    {s s' : SvmState} (h : parse4 input s = .ok res s') : s' = s := by
  unfold parse4 numAccounts at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := require_ok_elim h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [nextCursor_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [nextCursor_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [nextCursor_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [nextCursor_ok_pure h6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [skipAccounts_ok_pure h7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := rawLoadU64_ok_pure h8; subst s8
  cases k8; rfl

theorem parse5_ok_pure {input : Ptr}
    {res : AccountView × AccountView × AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr}
    {s s' : SvmState} (h : parse5 input s = .ok res s') : s' = s := by
  unfold parse5 numAccounts at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := require_ok_elim h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [nextCursor_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [nextCursor_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [nextCursor_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [nextCursor_ok_pure h6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [nextCursor_ok_pure h7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [skipAccounts_ok_pure h8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := rawLoadU64_ok_pure h9; subst s9
  cases k9; rfl

theorem parse6_ok_pure {input : Ptr}
    {res : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr}
    {s s' : SvmState} (h : parse6 input s = .ok res s') : s' = s := by
  unfold parse6 numAccounts at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := require_ok_elim h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [nextCursor_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [nextCursor_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [nextCursor_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [nextCursor_ok_pure h6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [nextCursor_ok_pure h7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [nextCursor_ok_pure h8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; rw [skipAccounts_ok_pure h9] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := rawLoadU64_ok_pure h10; subst s10
  cases k10; rfl

theorem parse7_ok_pure {input : Ptr}
    {res : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr}
    {s s' : SvmState} (h : parse7 input s = .ok res s') : s' = s := by
  unfold parse7 numAccounts at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := require_ok_elim h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [nextCursor_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [nextCursor_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [nextCursor_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [nextCursor_ok_pure h6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [nextCursor_ok_pure h7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [nextCursor_ok_pure h8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; rw [nextCursor_ok_pure h9] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; rw [skipAccounts_ok_pure h10] at k10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hs11⟩ := rawLoadU64_ok_pure h11; subst s11
  cases k11; rfl

theorem parse8_ok_pure {input : Ptr}
    {res : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr}
    {s s' : SvmState} (h : parse8 input s = .ok res s') : s' = s := by
  unfold parse8 numAccounts at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := require_ok_elim h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [nextCursor_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [nextCursor_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [nextCursor_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [nextCursor_ok_pure h6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [nextCursor_ok_pure h7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [nextCursor_ok_pure h8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; rw [nextCursor_ok_pure h9] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; rw [nextCursor_ok_pure h10] at k10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; rw [skipAccounts_ok_pure h11] at k11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, hs12⟩ := rawLoadU64_ok_pure h12; subst s12
  cases k12; rfl

theorem accRequireNonDup_ok_pure {acc : AccountView} {dupErr : UInt64} {s s' : SvmState}
    (h : AccountView.requireNonDup acc dupErr s = .ok () s') : s' = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := rawLoadU8_ok_pure h1; subst s1
  exact (require_ok_elim k1).2

theorem parseStrict2_ok_pure {input dupErr : UInt64}
    {res : AccountView × AccountView × LeanSVM.ByteSlice × Ptr} {s s' : SvmState}
    (h : parseStrict2 input dupErr s = .ok res s') : s' = s := by
  unfold parseStrict2 at h
  obtain ⟨p, s1, h1, k1⟩ := bind_ok_elim h; rw [parse2_ok_pure h1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [accRequireNonDup_ok_pure h2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [accRequireNonDup_ok_pure h3] at k3
  cases k3; rfl

theorem parseStrict3_ok_pure {input dupErr : UInt64}
    {res : AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr} {s s' : SvmState}
    (h : parseStrict3 input dupErr s = .ok res s') : s' = s := by
  unfold parseStrict3 at h
  obtain ⟨p, s1, h1, k1⟩ := bind_ok_elim h; rw [parse3_ok_pure h1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [accRequireNonDup_ok_pure h2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [accRequireNonDup_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [accRequireNonDup_ok_pure h4] at k4
  cases k4; rfl

theorem parseStrict4_ok_pure {input dupErr : UInt64}
    {res : AccountView × AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr} {s s' : SvmState}
    (h : parseStrict4 input dupErr s = .ok res s') : s' = s := by
  unfold parseStrict4 at h
  obtain ⟨p, s1, h1, k1⟩ := bind_ok_elim h; rw [parse4_ok_pure h1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [accRequireNonDup_ok_pure h2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [accRequireNonDup_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [accRequireNonDup_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [accRequireNonDup_ok_pure h5] at k5
  cases k5; rfl

theorem parseStrict5_ok_pure {input dupErr : UInt64}
    {res : AccountView × AccountView × AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr}
    {s s' : SvmState} (h : parseStrict5 input dupErr s = .ok res s') : s' = s := by
  unfold parseStrict5 at h
  obtain ⟨p, s1, h1, k1⟩ := bind_ok_elim h; rw [parse5_ok_pure h1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [accRequireNonDup_ok_pure h2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [accRequireNonDup_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [accRequireNonDup_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [accRequireNonDup_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [accRequireNonDup_ok_pure h6] at k6
  cases k6; rfl

theorem parseStrict6_ok_pure {input dupErr : UInt64}
    {res : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr}
    {s s' : SvmState} (h : parseStrict6 input dupErr s = .ok res s') : s' = s := by
  unfold parseStrict6 at h
  obtain ⟨p, s1, h1, k1⟩ := bind_ok_elim h; rw [parse6_ok_pure h1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [accRequireNonDup_ok_pure h2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [accRequireNonDup_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [accRequireNonDup_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [accRequireNonDup_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [accRequireNonDup_ok_pure h6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [accRequireNonDup_ok_pure h7] at k7
  cases k7; rfl

theorem parseStrict7_ok_pure {input dupErr : UInt64}
    {res : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr}
    {s s' : SvmState} (h : parseStrict7 input dupErr s = .ok res s') : s' = s := by
  unfold parseStrict7 at h
  obtain ⟨p, s1, h1, k1⟩ := bind_ok_elim h; rw [parse7_ok_pure h1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [accRequireNonDup_ok_pure h2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [accRequireNonDup_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [accRequireNonDup_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [accRequireNonDup_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [accRequireNonDup_ok_pure h6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [accRequireNonDup_ok_pure h7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [accRequireNonDup_ok_pure h8] at k8
  cases k8; rfl

theorem parseStrict8_ok_pure {input dupErr : UInt64}
    {res : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr}
    {s s' : SvmState} (h : parseStrict8 input dupErr s = .ok res s') : s' = s := by
  unfold parseStrict8 at h
  obtain ⟨p, s1, h1, k1⟩ := bind_ok_elim h; rw [parse8_ok_pure h1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [accRequireNonDup_ok_pure h2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [accRequireNonDup_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [accRequireNonDup_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [accRequireNonDup_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [accRequireNonDup_ok_pure h6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [accRequireNonDup_ok_pure h7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [accRequireNonDup_ok_pure h8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; rw [accRequireNonDup_ok_pure h9] at k9
  cases k9; rfl

/-! ============================================================================
    SECTION 4: PROTOCOL-FAVORABLE ROUNDING DIRECTION THEOREMS (9 DIVISIONS)
    ============================================================================
    Every fixed-point division in `Percolator/Program.lean` rounds strictly in
    the solvency-preserving / protocol-favorable direction:
    1. Winner PnL credit (`mulDiv64Sat` floor): `credit * POS_SCALE ≤ rawB * dK`
    2. Loser PnL debit (`mulDiv64CeilSat` ceil): `rawB * dK ≤ debit * POS_SCALE` (or saturated at u64::MAX)
    3. Haircut payout (`haircutPayoutU64` floor): `pay * totPnl ≤ posPnl * min(rPool, totPnl)` & `pay ≤ rPool`
    4. Margin requirement (`computeMarginReq` ceil): `effQty * markPrice * bps ≤ req * POS_SCALE * BPS_DEN`
    5. Trade / Liquidation fee (`mulDiv64Ceil` ceil): `notional * feeBps ≤ fee * BPS_DEN`
    6. LP Insurance shares minted (`mulDiv64` floor): `shares * nav ≤ amount * totalShares`
    7. LP Insurance withdrawal (`mulDiv64` floor): `payout * totalShares ≤ burnShares * ins`
    8. Post-ADL raw-basis mint (`postAdlRawAddU64` ceil): `(oi + qty) * raw ≤ oi * (raw + add)` (non-inflating!)
    9. Post-ADL proportional OI removal (`proportionalOiForRawU64` ceil): `rawClose * oi ≤ oiRem * raw`
    ============================================================================ -/

theorem floor_mul_div_le (a b d : Nat) (_hd : 0 < d) :
    ((a * b) / d) * d ≤ a * b := Nat.div_mul_le_self (a * b) d

theorem ceil_mul_div_ge (a b d : Nat) (hd : 0 < d) :
    a * b ≤ ((a * b + d - 1) / d) * d := by
  have h1 := Nat.div_add_mod (a * b + d - 1) d
  have h2 := Nat.mod_lt (a * b + d - 1) hd
  rw [Nat.mul_comm] at h1; omega

theorem rounding_winner_pnl_floor {rawB dK q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : mulDiv64 rawB dK POS_SCALE s = .ok q s') :
    q.toNat * POS_SCALE.toNat ≤ rawB.toNat * dK.toNat := by
  have ⟨hd, hq, _, _⟩ := mulDiv64_ok_spec rawB dK POS_SCALE q s s' hSpLo h
  rw [hq]; exact floor_mul_div_le rawB.toNat dK.toNat POS_SCALE.toNat hd

theorem rounding_loser_pnl_ceil {rawB dK q : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : mulDiv64Ceil rawB dK POS_SCALE s = .ok q s') :
    rawB.toNat * dK.toNat ≤ q.toNat * POS_SCALE.toNat := by
  have ⟨hd, hq, _, _⟩ := mulDiv64Ceil_ok_spec rawB dK POS_SCALE q s s' hSpLo h
  rw [hq]; exact ceil_mul_div_ge rawB.toNat dK.toNat POS_SCALE.toNat hd

theorem rounding_haircut_payout_floor {p rPool totPnl pay : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.haircutPayoutU64 p rPool totPnl s = .ok pay s') :
    pay.toNat * totPnl.toNat ≤ p.toNat * Nat.min rPool.toNat totPnl.toNat ∧
    pay.toNat ≤ p.toNat ∧
    (p.toNat ≤ totPnl.toNat → pay.toNat ≤ rPool.toNat) := by
  have ⟨_, _, hleP, hleR⟩ := haircutPayoutU64_ok_accUnchanged hSpLo hSpHi h
  refine ⟨?_, hleP, hleR⟩
  unfold Program.haircutPayoutU64 at h
  split at h
  · cases h; simp
  · have ⟨hd, hq, _, _⟩ := mulDiv64_ok_spec p _ totPnl pay s s' hSpLo h
    rw [hq]
    have hmin : (if rPool < totPnl then rPool else totPnl).toNat = Nat.min rPool.toNat totPnl.toNat := by
      by_cases hlt : rPool < totPnl
      · simp only [hlt, ↓reduceIte]
        have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
        exact (Nat.min_eq_left (Nat.le_of_lt hlt')).symm
      · simp only [hlt, ↓reduceIte]
        have hge : totPnl.toNat ≤ rPool.toNat := Nat.le_of_not_lt (fun h1 => hlt (UInt64.lt_iff_toNat_lt.mpr h1))
        exact (Nat.min_eq_right hge).symm
    rw [← hmin]; exact floor_mul_div_le p.toNat _ totPnl.toNat hd

theorem rounding_margin_req_ceil {eff markP bps req : UInt64} {s s' : SvmState}
    (hSpLo : 16 ≤ s.stackSp.toNat) (h : Program.computeMarginReq eff markP bps s = .ok req s') :
    eff.toNat * markP.toNat * bps.toNat ≤ req.toNat * (POS_SCALE.toNat * BPS_DEN.toNat) := by
  unfold Program.computeMarginReq at h
  split at h
  · rename_i hz
    cases h
    have he0 : eff = 0 := beq_iff_eq.mp hz; subst eff; simp
  · obtain ⟨notl, s1, h1, k1⟩ := bind_ok_elim h
    have ⟨hd1, hq1, _, _⟩ := mulDiv64Ceil_ok_spec eff markP POS_SCALE notl s s1 (by omega) h1
    have hsp1 := mulDiv64Ceil_stack_drop (by omega) h1
    have ⟨hd2, hq2, _, _⟩ := mulDiv64Ceil_ok_spec notl bps BPS_DEN req s1 s' (by omega) k1
    have h1ge : eff.toNat * markP.toNat ≤ notl.toNat * POS_SCALE.toNat := by
      rw [hq1]; exact ceil_mul_div_ge _ _ _ hd1
    have h2ge : notl.toNat * bps.toNat ≤ req.toNat * BPS_DEN.toNat := by
      rw [hq2]; exact ceil_mul_div_ge _ _ _ hd2
    have hmul1 : eff.toNat * markP.toNat * bps.toNat ≤ notl.toNat * POS_SCALE.toNat * bps.toNat :=
      Nat.mul_le_mul_right bps.toNat h1ge
    have hmul2 : notl.toNat * bps.toNat * POS_SCALE.toNat ≤ req.toNat * BPS_DEN.toNat * POS_SCALE.toNat :=
      Nat.mul_le_mul_right POS_SCALE.toNat h2ge
    have heq1 : notl.toNat * POS_SCALE.toNat * bps.toNat = notl.toNat * bps.toNat * POS_SCALE.toNat := by
      rw [Nat.mul_assoc, Nat.mul_comm POS_SCALE.toNat bps.toNat, ← Nat.mul_assoc]
    have heq2 : req.toNat * BPS_DEN.toNat * POS_SCALE.toNat = req.toNat * (POS_SCALE.toNat * BPS_DEN.toNat) := by
      rw [Nat.mul_assoc, Nat.mul_comm BPS_DEN.toNat POS_SCALE.toNat]
    omega

theorem rounding_fee_ceil {notl feeBps fee : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : mulDiv64Ceil notl feeBps BPS_DEN s = .ok fee s') :
    notl.toNat * feeBps.toNat ≤ fee.toNat * BPS_DEN.toNat := by
  have ⟨hd, hq, _, _⟩ := mulDiv64Ceil_ok_spec notl feeBps BPS_DEN fee s s' hSpLo h
  rw [hq]; exact ceil_mul_div_ge _ _ _ hd

theorem rounding_lp_shares_mint_floor {amount totSh nav minted : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : mulDiv64 amount totSh nav s = .ok minted s') :
    minted.toNat * nav.toNat ≤ amount.toNat * totSh.toNat := by
  have ⟨hd, hq, _, _⟩ := mulDiv64_ok_spec amount totSh nav minted s s' hSpLo h
  rw [hq]; exact floor_mul_div_le _ _ _ hd

theorem rounding_lp_withdraw_floor {burnSh ins totSh pay : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (h : mulDiv64 burnSh ins totSh s = .ok pay s') :
    pay.toNat * totSh.toNat ≤ burnSh.toNat * ins.toNat := by
  have ⟨hd, hq, _, _⟩ := mulDiv64_ok_spec burnSh ins totSh pay s s' hSpLo h
  rw [hq]; exact floor_mul_div_le _ _ _ hd

theorem rounding_postAdl_rawAdd_non_inflating {qty oiSide rawSide add : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hoiLe : oiSide.toNat ≤ rawSide.toNat)
    (h : Program.postAdlRawAddU64 qty oiSide rawSide s = .ok add s') :
    qty.toNat * rawSide.toNat ≤ add.toNat * oiSide.toNat := by
  unfold Program.postAdlRawAddU64 at h
  split at h
  · rename_i hz
    have hr0 : rawSide = 0 := beq_iff_eq.mp hz; subst rawSide; simp
  · obtain ⟨_, s1, hr, k1⟩ := bind_ok_elim h; have ⟨_, hs1⟩ := require_ok_elim hr; subst s1
    split at k1
    · rename_i heq
      cases k1
      have hoir : oiSide = rawSide := beq_iff_eq.mp heq; subst oiSide; exact Nat.le_refl _
    · obtain ⟨r, s2, h2, k2⟩ := bind_ok_elim k1
      have ⟨hd, hq, _, _⟩ := mulDiv64Ceil_ok_spec qty rawSide oiSide r s s2 hSpLo h2
      cases k2
      have hrGe : qty.toNat * rawSide.toNat ≤ r.toNat * oiSide.toNat := by
        rw [hq]; exact ceil_mul_div_ge _ _ _ hd
      by_cases hlt : r < qty
      · simp only [hlt, ↓reduceIte]
        have hle : r.toNat ≤ qty.toNat := Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
        exact Nat.le_trans hrGe (Nat.mul_le_mul_right oiSide.toNat hle)
      · simp only [hlt, ↓reduceIte]; exact hrGe

theorem rounding_proportionalOi_ceil {rawClose oiSide rawSide oiRem : UInt64} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hoiLe : oiSide.toNat ≤ rawSide.toNat)
    (h : Program.proportionalOiForRawU64 rawClose oiSide rawSide s = .ok oiRem s') :
    oiRem.toNat ≤ oiSide.toNat ∧
    (oiRem.toNat < oiSide.toNat → rawClose.toNat * oiSide.toNat ≤ oiRem.toNat * rawSide.toNat) := by
  unfold Program.proportionalOiForRawU64 at h
  split at h
  · rename_i hz
    cases h
    refine ⟨Nat.zero_le _, fun hlt => ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with rfl | rfl
    · simp at hlt
    · have : oiSide.toNat = 0 := by simp at hoiLe; exact hoiLe
      simp [this] at hlt
  · split at h
    · rename_i heq
      cases h
      have hoir : oiSide = rawSide := beq_iff_eq.mp heq; subst oiSide
      by_cases hlt : rawClose < rawSide
      · simp only [hlt, ↓reduceIte]
        exact ⟨Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt), fun _ => Nat.le_refl _⟩
      · simp only [hlt, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun hlt' => absurd hlt' (Nat.lt_irrefl _)⟩
    · obtain ⟨c, s1, h1, k1⟩ := bind_ok_elim h
      have ⟨hd, hq, _, _⟩ := mulDiv64Ceil_ok_spec rawClose oiSide rawSide c s s1 hSpLo h1
      cases k1
      have hcGe : rawClose.toNat * oiSide.toNat ≤ c.toNat * rawSide.toNat := by
        rw [hq]; exact ceil_mul_div_ge _ _ _ hd
      have hc1Ge : c.toNat ≤ (if c == 0 then (1 : UInt64) else c).toNat := by
        by_cases hc0 : (c == 0) = true
        · simp only [hc0, ↓reduceIte]; have : c = 0 := beq_iff_eq.mp hc0; subst c; decide
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
      by_cases hlt : (if c == 0 then (1 : UInt64) else c) < oiSide
      · simp only [hlt, ↓reduceIte]
        exact ⟨Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt),
          fun _ => Nat.le_trans hcGe (Nat.mul_le_mul_right rawSide.toNat hc1Ge)⟩
      · simp only [hlt, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun hlt' => absurd hlt' (Nat.lt_irrefl _)⟩

/-! ============================================================================
    SECTION 5: UNIVERSAL `List.foldl` AGGREGATE SUM LEMMAS
    ============================================================================
    Clean, zero-sorry induction lemmas linking single-account or two-account
    memory updates directly to `sumMarkets*` / `sumPortfolios*` aggregates!
    ============================================================================ -/

theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (acc : Nat) :
    xs.foldl (fun a x => a + f x) acc = acc + xs.foldl (fun a x => a + f x) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + f x), ih (f x), Nat.add_assoc]

theorem foldl_sum_eq_of_pointwise {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) :
    xs.foldl (fun a x => a + f x) 0 = xs.foldl (fun a x => a + g x) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (f x), foldl_add_shift g xs (g x)]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem foldl_sum_cons_zero {α : Type} (f : α → Nat) (x : α) (xs : List α) (hx : f x = 0) :
    (x :: xs).foldl (fun a y => a + f y) 0 = xs.foldl (fun a y => a + f y) 0 := by
  simp only [List.foldl_cons, Nat.zero_add, hx]

theorem foldl_sum_update_one {α : Type} [DecidableEq α] (f f' : α → Nat) (xs : List α) (t : α)
    (hNodup : xs.Nodup) (ht : t ∈ xs)
    (hOther : ∀ x ∈ xs, x ≠ t → f' x = f x) :
    xs.foldl (fun a x => a + f' x) 0 + f t = xs.foldl (fun a x => a + f x) 0 + f' t := by
  induction xs with
  | nil => cases ht
  | cons x xs ih =>
    have ⟨hxNotIn, hNodupXs⟩ := List.nodup_cons.mp hNodup
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f' xs (f' x), foldl_add_shift f xs (f x)]
    by_cases hxt : x = t
    · subst hxt
      have heq : xs.foldl (fun a y => a + f' y) 0 = xs.foldl (fun a y => a + f y) 0 :=
        foldl_sum_eq_of_pointwise f' f xs (fun y hy => hOther y (List.mem_cons_of_mem x hy) (fun h => hxNotIn (h ▸ hy)))
      rw [heq]; omega
    · have htXs : t ∈ xs := (List.mem_cons.mp ht).resolve_left (Ne.symm hxt)
      have hxEq : f' x = f x := hOther x (List.mem_cons_self ..) hxt
      have hRec := ih hNodupXs htXs (fun y hy hne => hOther y (List.mem_cons_of_mem x hy) hne)
      rw [hxEq]; omega

theorem foldl_sum_update_two {α : Type} [DecidableEq α] (f f' : α → Nat) (xs : List α) (t1 t2 : α)
    (hNodup : xs.Nodup) (ht1 : t1 ∈ xs) (ht2 : t2 ∈ xs) (hne : t1 ≠ t2)
    (hOther : ∀ x ∈ xs, x ≠ t1 → x ≠ t2 → f' x = f x) :
    xs.foldl (fun a x => a + f' x) 0 + f t1 + f t2 =
    xs.foldl (fun a x => a + f x) 0 + f' t1 + f' t2 := by
  let g : α → Nat := fun x => if x = t1 then f' t1 else f x
  have h1 : xs.foldl (fun a x => a + g x) 0 + f t1 = xs.foldl (fun a x => a + f x) 0 + f' t1 := by
    have := foldl_sum_update_one f g xs t1 hNodup ht1 (fun x _ hx => by simp [g, hx])
    simpa [g] using this
  have h2 : xs.foldl (fun a x => a + f' x) 0 + g t2 = xs.foldl (fun a x => a + g x) 0 + f' t2 := by
    apply foldl_sum_update_one g f' xs t2 hNodup ht2
    intro x hx hx2
    by_cases hx1 : x = t1
    · subst hx1; simp [g]
    · simp only [g, hx1, ↓reduceIte]; exact hOther x hx hx1 hx2
  have hg2 : g t2 = f t2 := by simp [g, Ne.symm hne]
  rw [hg2] at h2
  omega

theorem foldl_sum_filter_ne_zero {α : Type} [DecidableEq α] (f : α → Nat) (xs : List α) (t : α)
    (hZero : f t = 0) :
    (xs.filter (· ≠ t)).foldl (fun a x => a + f x) 0 = xs.foldl (fun a x => a + f x) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxt : x = t
    · subst hxt
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.foldl_cons, Nat.zero_add, hZero]
      exact ih
    · have hne : decide (x ≠ t) = true := decide_eq_true hxt
      simp only [List.filter_cons, hne, ↓reduceIte, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift f (xs.filter (· ≠ t)) (f x), foldl_add_shift f xs (f x), ih]

end Percolator.UserSecurity


