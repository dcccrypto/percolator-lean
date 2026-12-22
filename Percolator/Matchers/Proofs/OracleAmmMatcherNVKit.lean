import Percolator.Matchers.Proofs.OracleAmmMatcherSvm
import Percolator.Matchers.Abi.OracleAmmMatcher

/-!
# Percolator.Matchers.Proofs.OracleAmmMatcherNVKit

Fast equivalence kit (`zeroWords_noop` + `flattenMem` split) for `OracleAmmMatcherNV`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCpiFrameAuto
open LeanSVM.AccountView (dataPtr)
open Percolator Percolator.OracleAmmMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit Percolator.Matchers.Abi

theorem mkABounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (h1 : ms.length ≤ 255)
    (h2 : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (h3 : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size + 32 < 2 ^ 64) :
    AgaveTxBounds c ms sg ix :=
  ⟨h1, h2, h3⟩

/-! ### Fast Op 0 Non-Vacuity via `zeroWords_noop` (Eliminates 1,856-Closure Blowup) -/

private theorem writeU8_noop_of_eq {s : SvmState} {p : Ptr} {v : UInt8} (h : s.mem p = v) :
    s.writeU8 p v = s := by
  cases s
  simp only [SvmState.writeU8, SvmState.mk.injEq, and_true]
  funext x
  by_cases hx : x = p
  · subst hx
    simp only [beq_self_eq_true, ↓reduceIte]
    exact h.symm
  · simp only [beq_iff_eq, hx, ↓reduceIte]

private theorem writeU16_noop_of_zero {s : SvmState} {p : Ptr}
    (h0 : s.mem p = 0) (h1 : s.mem (p + 1) = 0) : s.writeU16 p 0 = s := by
  unfold SvmState.writeU16
  dsimp only
  change (s.writeU8 p 0).writeU8 (p + 1) 0 = s
  rw [writeU8_noop_of_eq h0, writeU8_noop_of_eq h1]

private theorem writeU32_noop_of_zero {s : SvmState} {p : Ptr}
    (h0 : s.mem p = 0) (h1 : s.mem (p + 1) = 0)
    (h2 : s.mem (p + 2) = 0) (h3 : s.mem (p + 3) = 0) : s.writeU32 p 0 = s := by
  unfold SvmState.writeU32
  dsimp only
  have h2' : p + 2 + 1 = p + 3 := by
    rw [UInt64.add_assoc]
    rfl
  change ((s.writeU16 p 0).writeU16 (p + 2) 0) = s
  rw [writeU16_noop_of_zero h0 h1, writeU16_noop_of_zero h2 (h2' ▸ h3)]

private theorem writeU64_noop_of_zero {s : SvmState} {p : Ptr}
    (hZ : ∀ k : Nat, k < 8 → s.mem (p + UInt64.ofNat k) = 0) :
    s.writeU64 p 0 = s := by
  have h0 : s.mem p = 0 := by
    have := hZ 0 (by decide)
    have hEq : p + UInt64.ofNat 0 = p := by simp
    rwa [hEq] at this
  have hE5 : p + 4 + 1 = p + UInt64.ofNat 5 := by
    rw [UInt64.add_assoc]
    rfl
  have hE6 : p + 4 + 2 = p + UInt64.ofNat 6 := by
    rw [UInt64.add_assoc]
    rfl
  have hE7 : p + 4 + 3 = p + UInt64.ofNat 7 := by
    rw [UInt64.add_assoc]
    rfl
  unfold SvmState.writeU64
  dsimp only
  change ((s.writeU32 p 0).writeU32 (p + UInt64.ofNat 4) 0) = s
  rw [writeU32_noop_of_zero h0 (hZ 1 (by decide)) (hZ 2 (by decide)) (hZ 3 (by decide)),
      writeU32_noop_of_zero (hZ 4 (by decide)) (hE5 ▸ hZ 5 (by decide))
        (hE6 ▸ hZ 6 (by decide)) (hE7 ▸ hZ 7 (by decide))]

private theorem zeroWords_noop {base : Ptr} :
    ∀ {off nWords : UInt64} {s : SvmState},
    base.toNat + off.toNat + nWords.toNat * 8 < 2 ^ 64 →
    (∀ x : Ptr, inSpanNat (base + off) (nWords.toNat * 8) x → s.mem x = 0) →
    CPI.zeroWords base off nWords s = .ok () s := by
  intro off nWords
  induction off, nWords using CPI.zeroWords.induct with
  | case1 off nWords hZeroW =>
    intro s _ _
    rw [CPI.zeroWords]
    simp only [hZeroW, ↓reduceDIte]
    rfl
  | case2 off nWords hNot ih =>
    intro s hFit hZero
    rw [CPI.zeroWords]
    simp only [hNot]
    have hPosN : 0 < nWords.toNat := by
      have hNe : nWords ≠ 0 := by
        intro hEq
        apply hNot
        rw [hEq]
        rfl
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hNeN : nWords.toNat ≠ 0 := fun h => hNe (UInt64.toNat_inj.mp (h.trans h0.symm))
      omega
    have hBO : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have hW : s.writeU64 (base + off) 0 = s := by
      apply writeU64_noop_of_zero
      intro k hk
      apply hZero
      have hX := u64_add_ofNat_toNat_noWrap (a := base + off) (k := k) (by omega)
      exact ⟨by omega, by omega⟩
    show (storeU64 base off 0 >>= fun _ => CPI.zeroWords base (off + 8) (nWords - 1)) s = .ok () s
    simp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64, hW]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hOff8 : (off + 8).toNat = off.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [h8]
        omega), h8]
    have hSub1 : (nWords - 1).toNat = nWords.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [h1]
        omega)), h1]
    apply ih (by omega)
    intro x hx
    apply hZero
    have hBO8 : (base + (off + 8)).toNat = base.toNat + off.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), hOff8]
      omega
    obtain ⟨hxLo, hxHi⟩ := hx
    exact ⟨by omega, by omega⟩

private theorem bind_eq_of {α β : Type} {m : SolanaM α} {f g : α → SolanaM β} {st : SvmState}
    (hfg : ∀ a st', m st = .ok a st' → f a st' = g a st') :
    (m >>= f) st = (m >>= g) st := by
  simp only [Bind.bind, SolanaM.bind]
  cases hm : m st with
  | err e => rfl
  | ok a st' => exact hfg a st' hm

private theorem ro_bind_eq {α β : Type} {m : SolanaM α} {f g : α → SolanaM β} {st : SvmState}
    (hro : ReadOnly m) (hfg : ∀ a, f a st = g a st) :
    (m >>= f) st = (m >>= g) st :=
  bind_eq_of fun a st' hm => by
    rw [hro hm]
    exact hfg a

private theorem bind_noop_eq {β : Type} {m : SolanaM Unit} {f : Unit → SolanaM β} {st : SvmState}
    (h : m st = .ok () st) : (m >>= f) st = f () st := by
  simp only [Bind.bind, SolanaM.bind, h]

private def memClkOrCtx (s0 s : SvmState) (d : Ptr) : Prop :=
  ∀ x : Ptr, ¬((s0.stackSp.toNat - 40 ≤ x.toNat ∧ x.toNat < s0.stackSp.toNat) ∨
    inSpanNat d 1856 x) → s.mem x = s0.mem x

def flattenMem (s0 : SvmState) (d : Ptr) (s : SvmState) : SvmState :=
  { s with mem := fun x =>
      if (s0.stackSp.toNat - 40 ≤ x.toNat && x.toNat < s0.stackSp.toNat) ||
         (d.toNat ≤ x.toNat && x.toNat < d.toNat + 1856) then
        s.mem x
      else
        s0.mem x }

private theorem flattenMem_eq_of_frame {s0 s : SvmState} {d : Ptr}
    (h : memClkOrCtx s0 s d) : flattenMem s0 d s = s := by
  cases s
  simp only [flattenMem, SvmState.mk.injEq, and_true]
  funext x
  by_cases hIn : (s0.stackSp.toNat - 40 ≤ x.toNat ∧ x.toNat < s0.stackSp.toNat) ∨
      (d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 1856)
  · rcases hIn with ⟨h1, h2⟩ | ⟨h2, h3⟩
    · simp [h1, h2]
    · simp [h2, h3]
  · have h1 : ¬(s0.stackSp.toNat - 40 ≤ x.toNat ∧ x.toNat < s0.stackSp.toNat) :=
      fun h' => hIn (Or.inl h')
    have h2 : ¬(d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 1856) :=
      fun h' => hIn (Or.inr h')
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h1, h2, or_self, ↓reduceIte]
    exact (h x hIn).symm

private theorem bind_assoc_eval {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β)
    (g : β → SolanaM γ) (s : SvmState) :
    ((m >>= f) >>= g) s = (m >>= fun a => f a >>= g) s := by
  simp only [Bind.bind, SolanaM.bind]
  cases m s with
  | err e => rfl
  | ok a s1 => rfl

private theorem bind_assoc_eq {α β γ : Type} {m : SolanaM α} {f : α → SolanaM γ}
    {f' : α → SolanaM β} {g : β → SolanaM γ} {st : SvmState}
    (hfg : ∀ a st', m st = .ok a st' → f a st' = (f' a >>= g) st') :
    (m >>= f) st = ((m >>= f') >>= g) st := by
  rw [bind_assoc_eval]
  exact bind_eq_of hfg

private theorem ro_bind_assoc_eq {α β γ : Type} {m : SolanaM α} {f : α → SolanaM γ}
    {f' : α → SolanaM β} {g : β → SolanaM γ} {st : SvmState}
    (hro : ReadOnly m) (hfg : ∀ a, f a st = (f' a >>= g) st) :
    (m >>= f) st = ((m >>= f') >>= g) st := by
  rw [bind_assoc_eval]
  exact ro_bind_eq hro hfg

def aInitFastPre (input : Ptr) : SolanaM (Ptr × Ptr × Ptr × Ptr × UInt64) := do
  let (n, ctx, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 6 && ix.len >= 64) Err.invalidInstructionData
  let lpPflAcc ← AccountView.nextCursor ctx
  let percProg ← AccountView.nextCursor lpPflAcc
  let feed0    ← AccountView.nextCursor percProg
  SolanaM.require ((← rawLoadU8 ctx) == ABI.nonDupMarker &&
                   (← rawLoadU8 lpPflAcc) == ABI.nonDupMarker &&
                   (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
  SolanaM.require (← AccountView.isSigner ctx) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == AmmOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr ctx) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (!(← ammPubkeyIsZero (AccountView.keyPtr lpPflAcc))) PErr.invalidParams
  SolanaM.require (← AccountView.isExecutable percProg) PErr.invalidParams
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) PErr.invalidParams
  let paused            ← loadU8  ix.ptr 1
  let nMkts8            ← loadU8  ix.ptr 2
  let nMkts             := nMkts8.toUInt64
  SolanaM.require (paused <= 1 && nMkts >= 1 && nMkts <= MAX_LEGS) PErr.invalidParams
  SolanaM.require (n >= 3 + nMkts * 3 && ix.len >= 64 + nMkts * 80) Err.invalidInstructionData
  let baseSpreadBps     ← loadU64 ix.ptr 4
  let reduceSpreadBps   ← loadU64 ix.ptr 12
  let maxSkewBps        ← loadU64 ix.ptr 20
  let impactBps         ← loadU64 ix.ptr 28
  let confMultBps       ← loadU64 ix.ptr 36
  let maxUtilBps        ← loadU64 ix.ptr 44
  let crossBetaBps      ← loadU16 ix.ptr 52
  let toxicFlowMaxBps   ← loadU16 ix.ptr 54
  let basisSurchargeBps ← loadU16 ix.ptr 56
  let quadImpactBps     ← loadU16 ix.ptr 58
  let volMultBps        ← loadU16 ix.ptr 60
  let ewmaDecaySlots    ← loadU16 ix.ptr 62
  let cross64 := crossBetaBps.toUInt64
  let tox64   := toxicFlowMaxBps.toUInt64
  let bas64   := basisSurchargeBps.toUInt64
  let quad64  := quadImpactBps.toUInt64
  let vol64   := volMultBps.toUInt64
  SolanaM.require (baseSpreadBps >= 1 && reduceSpreadBps <= baseSpreadBps && baseSpreadBps <= BPS_DEN &&
                   cross64 <= baseSpreadBps &&
                   maxSkewBps <= BPS_DEN &&
                   maxSkewBps + cross64 <= baseSpreadBps + reduceSpreadBps &&
                   impactBps <= BPS_DEN && quad64 <= BPS_DEN &&
                   tox64 <= BPS_DEN && bas64 <= 50_000 && vol64 <= 50_000 &&
                   confMultBps >= 10_000 && confMultBps <= 50_000 &&
                   maxUtilBps >= 1 && maxUtilBps <= 20_000) PErr.invalidParams
  let cooldownSlots ← ammOptIxU64 ix (64 + nMkts * 80 + 8) (64 + nMkts * 80)
  SolanaM.require (cooldownSlots <= MAX_AMM_COOLDOWN) PErr.invalidParams
  let curSlot ← getClockSlot
  let d := AccountView.dataPtr ctx
  storeU32 d AmmOff.magic MAGIC_MRET
  storeU32 d AmmOff.status 0
  storeU64 d AmmOff.cooldownSlots cooldownSlots
  storeU64 d AmmOff.startSlot     curSlot
  storeU64 d AmmOff.lastRewardSlot curSlot
  seedAmmMinEquity d lpPflAcc percProg
  pubkeyCopy (d + AmmOff.lpPfl)          (AccountView.keyPtr lpPflAcc)
  pubkeyCopy (d + AmmOff.percolatorProg) (AccountView.keyPtr percProg)
  storeU64 d AmmOff.baseSpreadBps     baseSpreadBps
  storeU64 d AmmOff.reduceSpreadBps   reduceSpreadBps
  storeU64 d AmmOff.maxSkewBps        maxSkewBps
  storeU8  d AmmOff.paused            paused
  storeU8  d AmmOff.allowedCount      nMkts8
  storeU16 d AmmOff.crossBetaBps      crossBetaBps
  storeU16 d AmmOff.toxicFlowMaxBps   toxicFlowMaxBps
  storeU16 d AmmOff.basisSurchargeBps basisSurchargeBps
  storeU64 d AmmOff.impactBps         impactBps
  storeU64 d AmmOff.confMultBps       confMultBps
  storeU64 d AmmOff.maxUtilBps        maxUtilBps
  storeU16 d AmmOff.quadImpactBps     quadImpactBps
  storeU16 d AmmOff.volMultBps        volMultBps
  storeU16 d AmmOff.ewmaDecaySlots    ewmaDecaySlots
  pure (d, ix.ptr, AccountView.keyPtr percProg, feed0, nMkts)

def aInitFastPost (s0 : SvmState) (r : Ptr × Ptr × Ptr × Ptr × UInt64) : SolanaM Unit :=
  fun sMid => initAmmMarketsLoop r.1 r.2.1 r.2.2.1 r.2.2.2.1 0 r.2.2.2.2 (flattenMem s0 r.1 sMid)

/-- Split mirror of `handleInitOracleAmm` enabling independent kernel evaluation of the
    pre-loop prefix and `initAmmMarketsLoop` without exceeding default kernel recursion depth. -/
def handleInitOracleAmmFast (s0 : SvmState) (input : Ptr) : SolanaM Unit :=
  aInitFastPre input >>= aInitFastPost s0

private theorem nextCursor_ro (p : Ptr) : ReadOnly (AccountView.nextCursor p) := by
  intro s0 r t h
  unfold AccountView.nextCursor at h
  obtain ⟨_, _, h1, h⟩ := step_bind h
  cases h1
  split at h
  · obtain ⟨_, _, h2, h⟩ := step_bind h
    cases h2
    cases h
    rfl
  · cases h
    rfl

private theorem ammOptIxU64_ro (ix : LeanSVM.ByteSlice) (a b : UInt64) :
    ReadOnly (ammOptIxU64 ix a b) := by
  intro s0 r t h
  unfold ammOptIxU64 at h
  split at h
  · cases h
    rfl
  · cases h
    rfl

private theorem rawLoadU8_ro (p : Ptr) : ReadOnly (rawLoadU8 p) := fun h => by
  cases h
  rfl

private theorem isSigner_ro (p : Ptr) : ReadOnly (AccountView.isSigner p) := fun h => by
  unfold AccountView.isSigner at h
  cases h
  rfl

private theorem isWritable_ro (p : Ptr) : ReadOnly (AccountView.isWritable p) := fun h => by
  unfold AccountView.isWritable at h
  cases h
  rfl

private theorem isExecutable_ro (p : Ptr) : ReadOnly (AccountView.isExecutable p) :=
  fun h => by
    unfold AccountView.isExecutable at h
    cases h
    rfl

private theorem ammPubkeyIsZero_ro (p : Ptr) : ReadOnly (ammPubkeyIsZero p) :=
  fun h => (ammPubkeyIsZero_spec h).1

private theorem init_chunk1_eq {β : Type} {input ctx : Ptr} {s : SvmState}
    {k1 : UInt64 → Ptr → LeanSVM.ByteSlice → Ptr → Ptr → Ptr → Ptr → SolanaM Unit}
    {k2 : UInt64 → Ptr → LeanSVM.ByteSlice → Ptr → Ptr → Ptr → Ptr → SolanaM β}
    {g : β → SolanaM Unit}
    (hParse : ∀ r s', Input.parseIxOnly input s = .ok r s' → r.2.1 = ctx ∧ s' = s)
    (hk : ∀ n ix progId lpPflAcc percProg feed0,
      k1 n ctx ix progId lpPflAcc percProg feed0 s =
        (k2 n ctx ix progId lpPflAcc percProg feed0 >>= g) s) :
    (do
      let (n, ctx', ix, progId) ← Input.parseIxOnly input
      SolanaM.require (n >= 6 && ix.len >= 64) Err.invalidInstructionData
      let lpPflAcc ← AccountView.nextCursor ctx'
      let percProg ← AccountView.nextCursor lpPflAcc
      let feed0    ← AccountView.nextCursor percProg
      SolanaM.require ((← rawLoadU8 ctx') == ABI.nonDupMarker &&
                       (← rawLoadU8 lpPflAcc) == ABI.nonDupMarker &&
                       (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
      SolanaM.require (← AccountView.isSigner ctx') Err.missingRequiredSignature
      SolanaM.require (← AccountView.isWritable ctx') Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx') progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen ctx') == AmmOff.size) Err.invalidAccountData
      k1 n ctx' ix progId lpPflAcc percProg feed0) s =
    ((do
      let (n, ctx', ix, progId) ← Input.parseIxOnly input
      SolanaM.require (n >= 6 && ix.len >= 64) Err.invalidInstructionData
      let lpPflAcc ← AccountView.nextCursor ctx'
      let percProg ← AccountView.nextCursor lpPflAcc
      let feed0    ← AccountView.nextCursor percProg
      SolanaM.require ((← rawLoadU8 ctx') == ABI.nonDupMarker &&
                       (← rawLoadU8 lpPflAcc) == ABI.nonDupMarker &&
                       (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
      SolanaM.require (← AccountView.isSigner ctx') Err.missingRequiredSignature
      SolanaM.require (← AccountView.isWritable ctx') Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx') progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen ctx') == AmmOff.size) Err.invalidAccountData
      k2 n ctx' ix progId lpPflAcc percProg feed0) >>= g) s := by
  apply bind_assoc_eq
  rintro ⟨n, ctx', ix, progId⟩ s0 hP
  obtain ⟨hCtxEq, hS0Eq⟩ := hParse _ _ hP
  dsimp only at hCtxEq ⊢
  rw [hCtxEq, hS0Eq]
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (nextCursor_ro _) fun lpPflAcc => ?_
  refine ro_bind_assoc_eq (nextCursor_ro _) fun percProg => ?_
  refine ro_bind_assoc_eq (nextCursor_ro _) fun feed0 => ?_
  refine ro_bind_assoc_eq (rawLoadU8_ro _) fun _ => ?_
  refine ro_bind_assoc_eq (rawLoadU8_ro _) fun _ => ?_
  refine ro_bind_assoc_eq (rawLoadU8_ro _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (isSigner_ro _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (isWritable_ro _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.pubkeyEq' _ _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.dataLen _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  exact hk n ix progId lpPflAcc percProg feed0

private theorem init_chunk2_eq {β : Type} {ctx lpPflAcc percProg progId : Ptr}
    {ix : LeanSVM.ByteSlice} {s : SvmState}
    {k1 : UInt8 → UInt8 → SolanaM Unit} {k2 : UInt8 → UInt8 → SolanaM β} {g : β → SolanaM Unit}
    (hk : ∀ paused nMkts8, k1 paused nMkts8 s = (k2 paused nMkts8 >>= g) s) :
    (do
      SolanaM.require ((← loadU32 (AccountView.dataPtr ctx) 0) == 0) Err.accountAlreadyInitialized
      SolanaM.require (!(← ammPubkeyIsZero (AccountView.keyPtr lpPflAcc))) PErr.invalidParams
      SolanaM.require (← AccountView.isExecutable percProg) PErr.invalidParams
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) PErr.invalidParams
      let paused ← loadU8 ix.ptr 1
      let nMkts8 ← loadU8 ix.ptr 2
      k1 paused nMkts8) s =
    ((do
      SolanaM.require ((← loadU32 (AccountView.dataPtr ctx) 0) == 0) Err.accountAlreadyInitialized
      SolanaM.require (!(← ammPubkeyIsZero (AccountView.keyPtr lpPflAcc))) PErr.invalidParams
      SolanaM.require (← AccountView.isExecutable percProg) PErr.invalidParams
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) PErr.invalidParams
      let paused ← loadU8 ix.ptr 1
      let nMkts8 ← loadU8 ix.ptr 2
      k2 paused nMkts8) >>= g) s := by
  refine ro_bind_assoc_eq (ReadOnly.loadU32 _ _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (ammPubkeyIsZero_ro _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (isExecutable_ro _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.pubkeyEq' _ _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU8 _ _) fun paused => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU8 _ _) fun nMkts8 => ?_
  exact hk paused nMkts8

private theorem init_chunk3_eq {β : Type} {ctx : Ptr} {ix : LeanSVM.ByteSlice} {n : UInt64}
    {paused nMkts8 : UInt8} {s : SvmState}
    {k1 : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
      UInt16 → UInt16 → UInt16 → UInt16 → UInt16 → UInt16 → UInt64 → UInt64 → SolanaM Unit}
    {k2 : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
      UInt16 → UInt16 → UInt16 → UInt16 → UInt16 → UInt16 → UInt64 → UInt64 → SolanaM β}
    {g : β → SolanaM Unit}
    (hFit : (dataPtr ctx).toNat + 1856 < 2 ^ 64)
    (hAbove : STACK_MEM_HI.toNat ≤ (dataPtr ctx).toNat)
    (hLo : 41 ≤ s.stackSp.toNat) (hSpNe : s.stackSp - 40 ≠ 0)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hZero : ∀ x : Ptr, inSpanNat (dataPtr ctx) 1856 x → s.mem x = 0)
    (hk : ∀ baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps
      crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots
      cooldownSlots curSlot sClk,
      memClkOrCtx s sClk (dataPtr ctx) →
      sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      k1 baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps
        crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots
        cooldownSlots curSlot sClk =
      (k2 baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps
        crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots
        cooldownSlots curSlot >>= g) sClk) :
    (do
      let nMkts             := nMkts8.toUInt64
      SolanaM.require (paused <= 1 && nMkts >= 1 && nMkts <= MAX_LEGS) PErr.invalidParams
      SolanaM.require (n >= 3 + nMkts * 3 && ix.len >= 64 + nMkts * 80) Err.invalidInstructionData
      let baseSpreadBps     ← loadU64 ix.ptr 4
      let reduceSpreadBps   ← loadU64 ix.ptr 12
      let maxSkewBps        ← loadU64 ix.ptr 20
      let impactBps         ← loadU64 ix.ptr 28
      let confMultBps       ← loadU64 ix.ptr 36
      let maxUtilBps        ← loadU64 ix.ptr 44
      let crossBetaBps      ← loadU16 ix.ptr 52
      let toxicFlowMaxBps   ← loadU16 ix.ptr 54
      let basisSurchargeBps ← loadU16 ix.ptr 56
      let quadImpactBps     ← loadU16 ix.ptr 58
      let volMultBps        ← loadU16 ix.ptr 60
      let ewmaDecaySlots    ← loadU16 ix.ptr 62
      let cross64 := crossBetaBps.toUInt64
      let tox64   := toxicFlowMaxBps.toUInt64
      let bas64   := basisSurchargeBps.toUInt64
      let quad64  := quadImpactBps.toUInt64
      let vol64   := volMultBps.toUInt64
      SolanaM.require (baseSpreadBps >= 1 && reduceSpreadBps <= baseSpreadBps && baseSpreadBps <= BPS_DEN &&
                       cross64 <= baseSpreadBps &&
                       maxSkewBps <= BPS_DEN &&
                       maxSkewBps + cross64 <= baseSpreadBps + reduceSpreadBps &&
                       impactBps <= BPS_DEN && quad64 <= BPS_DEN &&
                       tox64 <= BPS_DEN && bas64 <= 50_000 && vol64 <= 50_000 &&
                       confMultBps >= 10_000 && confMultBps <= 50_000 &&
                       maxUtilBps >= 1 && maxUtilBps <= 20_000) PErr.invalidParams
      let cooldownSlots ← ammOptIxU64 ix (64 + nMkts * 80 + 8) (64 + nMkts * 80)
      SolanaM.require (cooldownSlots <= MAX_AMM_COOLDOWN) PErr.invalidParams
      let curSlot ← getClockSlot
      let d := AccountView.dataPtr ctx
      CPI.zeroWords d 0 (AmmOff.size >>> 3)
      k1 baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps
        crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots
        cooldownSlots curSlot) s =
    ((do
      let nMkts             := nMkts8.toUInt64
      SolanaM.require (paused <= 1 && nMkts >= 1 && nMkts <= MAX_LEGS) PErr.invalidParams
      SolanaM.require (n >= 3 + nMkts * 3 && ix.len >= 64 + nMkts * 80) Err.invalidInstructionData
      let baseSpreadBps     ← loadU64 ix.ptr 4
      let reduceSpreadBps   ← loadU64 ix.ptr 12
      let maxSkewBps        ← loadU64 ix.ptr 20
      let impactBps         ← loadU64 ix.ptr 28
      let confMultBps       ← loadU64 ix.ptr 36
      let maxUtilBps        ← loadU64 ix.ptr 44
      let crossBetaBps      ← loadU16 ix.ptr 52
      let toxicFlowMaxBps   ← loadU16 ix.ptr 54
      let basisSurchargeBps ← loadU16 ix.ptr 56
      let quadImpactBps     ← loadU16 ix.ptr 58
      let volMultBps        ← loadU16 ix.ptr 60
      let ewmaDecaySlots    ← loadU16 ix.ptr 62
      let cross64 := crossBetaBps.toUInt64
      let tox64   := toxicFlowMaxBps.toUInt64
      let bas64   := basisSurchargeBps.toUInt64
      let quad64  := quadImpactBps.toUInt64
      let vol64   := volMultBps.toUInt64
      SolanaM.require (baseSpreadBps >= 1 && reduceSpreadBps <= baseSpreadBps && baseSpreadBps <= BPS_DEN &&
                       cross64 <= baseSpreadBps &&
                       maxSkewBps <= BPS_DEN &&
                       maxSkewBps + cross64 <= baseSpreadBps + reduceSpreadBps &&
                       impactBps <= BPS_DEN && quad64 <= BPS_DEN &&
                       tox64 <= BPS_DEN && bas64 <= 50_000 && vol64 <= 50_000 &&
                       confMultBps >= 10_000 && confMultBps <= 50_000 &&
                       maxUtilBps >= 1 && maxUtilBps <= 20_000) PErr.invalidParams
      let cooldownSlots ← ammOptIxU64 ix (64 + nMkts * 80 + 8) (64 + nMkts * 80)
      SolanaM.require (cooldownSlots <= MAX_AMM_COOLDOWN) PErr.invalidParams
      let curSlot ← getClockSlot
      k2 baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps
        crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots
        cooldownSlots curSlot) >>= g) s := by
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU64 _ _) fun baseSpreadBps => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU64 _ _) fun reduceSpreadBps => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU64 _ _) fun maxSkewBps => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU64 _ _) fun impactBps => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU64 _ _) fun confMultBps => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU64 _ _) fun maxUtilBps => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU16 _ _) fun crossBetaBps => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU16 _ _) fun toxicFlowMaxBps => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU16 _ _) fun basisSurchargeBps => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU16 _ _) fun quadImpactBps => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU16 _ _) fun volMultBps => ?_
  refine ro_bind_assoc_eq (ReadOnly.loadU16 _ _) fun ewmaDecaySlots => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  refine ro_bind_assoc_eq (ammOptIxU64_ro _ _ _) fun cooldownSlots => ?_
  refine ro_bind_assoc_eq (ReadOnly.require _ _) fun _ => ?_
  apply bind_assoc_eq
  intro curSlot sClk hClk
  have hClkRes := getClockSlot_ok_spec _ s sClk (by omega) hSpNe hClk
  have hClkMem := hClkRes.2.2
  have hClkFr : memClkOrCtx s sClk (dataPtr ctx) := by
    intro x hx
    apply hClkMem x
    intro hIn
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [h40]
        omega)), h40]
    have ⟨hLoIn, hHiIn⟩ : (s.stackSp - 40).toNat ≤ x.toNat ∧ x.toNat < (s.stackSp - 40).toNat + 40 := hIn
    exact hx (Or.inl ⟨by omega, by omega⟩)
  have hZWords : (AmmOff.size >>> 3).toNat = 232 := by decide
  have h0N : (0 : UInt64).toNat = 0 := rfl
  have hNoop : CPI.zeroWords (dataPtr ctx) 0 (AmmOff.size >>> 3) sClk = .ok () sClk := by
    apply zeroWords_noop (by
      rw [h0N, hZWords]
      omega)
    intro x hx
    have hD0 : dataPtr ctx + 0 = dataPtr ctx := by simp
    rw [hD0, hZWords] at hx
    have hClkEq : sClk.mem x = s.mem x := by
      apply hClkMem x
      intro hIn
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          rw [h40]
          omega)), h40]
      have ⟨_, hHiIn⟩ : (s.stackSp - 40).toNat ≤ x.toNat ∧ x.toNat < (s.stackSp - 40).toNat + 40 := hIn
      obtain ⟨hxLo, _⟩ := hx
      omega
    exact hClkEq.trans (hZero x hx)
  have hSpClk : sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hClkRes.2.1]
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [h40]
        omega)), h40]
    omega
  rw [bind_noop_eq hNoop]
  exact hk baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps
    crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots
    cooldownSlots curSlot sClk hClkFr hSpClk

private theorem frame_bind_eq {α β : Type} {m : SolanaM α} {f g : α → SolanaM β}
    {s0 s : SvmState} {d : Ptr}
    (hFr : MemStackOr s0 s (inSpanNat d 1856))
    (hm : ∀ a s', m s = .ok a s' → MemStackOr s s' (inSpanNat d 1856))
    (hfg : ∀ a s', MemStackOr s0 s' (inSpanNat d 1856) → f a s' = g a s') :
    (m >>= f) s = (m >>= g) s :=
  bind_eq_of fun a s' h => hfg a s' (fun x hx => (hm a s' h x hx).trans (hFr x hx))

private theorem storeU8_fr {d : Ptr} (off : Ptr) {v : UInt8}
    (hFit : d.toNat + 1856 < 2 ^ 64) (hO : off.toNat + 1 ≤ 1856) {s : SvmState} :
    ∀ a s', storeU8 d off v s = .ok a s' →
      (∀ x : Ptr, ¬inSpanNat d 1856 x → s'.mem x = s.mem x) ∧ s'.stackSp = s.stackSp := by
  intro a s' hm
  have hEq := (SvmStep.ok.inj hm).2.symm
  rw [hEq]
  have hA := u64_add_toNat_noWrap (a := d) (b := off) (by omega)
  refine ⟨fun x hx => ?_, rfl⟩
  simp only [SvmState.writeU8]
  split
  · rename_i hX
    have hEqX := beq_iff_eq.mp hX
    subst hEqX
    exact absurd ⟨by omega, by omega⟩ hx
  · rfl

private theorem storeU16_fr {d : Ptr} (off : Ptr) {v : UInt16}
    (hFit : d.toNat + 1856 < 2 ^ 64) (hO : off.toNat + 2 ≤ 1856) {s : SvmState} :
    ∀ a s', storeU16 d off v s = .ok a s' →
      (∀ x : Ptr, ¬inSpanNat d 1856 x → s'.mem x = s.mem x) ∧ s'.stackSp = s.stackSp := by
  intro a s' hm
  have hEq := (SvmStep.ok.inj hm).2.symm
  rw [hEq]
  have hA := u64_add_toNat_noWrap (a := d) (b := off) (by omega)
  refine ⟨fun x hx => writeU16_mem_outside' (by omega) (by
    by_cases hLt : x.toNat < (d + off).toNat
    · exact Or.inl hLt
    · right
      exact Classical.byContradiction fun hGe => hx ⟨by omega, by omega⟩), rfl⟩

private theorem storeU32_fr {d : Ptr} (off : Ptr) {v : UInt32}
    (hFit : d.toNat + 1856 < 2 ^ 64) (hO : off.toNat + 4 ≤ 1856) {s : SvmState} :
    ∀ a s', storeU32 d off v s = .ok a s' →
      (∀ x : Ptr, ¬inSpanNat d 1856 x → s'.mem x = s.mem x) ∧ s'.stackSp = s.stackSp := by
  intro a s' hm
  have hEq := (SvmStep.ok.inj hm).2.symm
  rw [hEq]
  have hA := u64_add_toNat_noWrap (a := d) (b := off) (by omega)
  refine ⟨fun x hx => writeU32_mem_outside' (by omega) (by
    by_cases hLt : x.toNat < (d + off).toNat
    · exact Or.inl hLt
    · right
      exact Classical.byContradiction fun hGe => hx ⟨by omega, by omega⟩), rfl⟩

private theorem storeU64_fr {d : Ptr} (off : Ptr) {v : UInt64}
    (hFit : d.toNat + 1856 < 2 ^ 64) (hO : off.toNat + 8 ≤ 1856) {s : SvmState} :
    ∀ a s', storeU64 d off v s = .ok a s' →
      (∀ x : Ptr, ¬inSpanNat d 1856 x → s'.mem x = s.mem x) ∧ s'.stackSp = s.stackSp := by
  intro a s' hm
  have hEq := (SvmStep.ok.inj hm).2.symm
  rw [hEq]
  have hA := u64_add_toNat_noWrap (a := d) (b := off) (by omega)
  refine ⟨fun x hx => writeU64_mem_outside (by omega) (by
    by_cases hLt : x.toNat < (d + off).toNat
    · exact Or.inl hLt
    · right
      exact Classical.byContradiction fun hGe => hx ⟨by omega, by omega⟩), rfl⟩

private theorem rawStoreU64_fr {d p : Ptr} {v : UInt64}
    (hFit : d.toNat + 1856 < 2 ^ 64)
    (hLo : d.toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ d.toNat + 1856) {s : SvmState} :
    ∀ a s', rawStoreU64 p v s = .ok a s' →
      (∀ x : Ptr, ¬inSpanNat d 1856 x → s'.mem x = s.mem x) ∧ s'.stackSp = s.stackSp := by
  intro a s' hm
  have hEq := (SvmStep.ok.inj hm).2.symm
  rw [hEq]
  refine ⟨fun x hx => writeU64_mem_outside (by omega) (by
    by_cases hLt : x.toNat < p.toNat
    · exact Or.inl hLt
    · right
      exact Classical.byContradiction fun hGe => hx ⟨by omega, by omega⟩), rfl⟩

private theorem pubkeyCopy_fr {d : Ptr} (off : Ptr) {src : Ptr}
    (hFit : d.toNat + 1856 < 2 ^ 64) (hO : off.toNat + 32 ≤ 1856) {s : SvmState} :
    ∀ a s', pubkeyCopy (d + off) src s = .ok a s' →
      (∀ x : Ptr, ¬inSpanNat d 1856 x → s'.mem x = s.mem x) ∧ s'.stackSp = s.stackSp := by
  intro a s' hm
  unfold pubkeyCopy at hm
  have hA := u64_add_toNat_noWrap (a := d) (b := off) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hA8 := u64_add_toNat_noWrap (a := d + off) (b := 8) (by omega)
  have hA16 := u64_add_toNat_noWrap (a := d + off) (b := 16) (by omega)
  have hA24 := u64_add_toNat_noWrap (a := d + off) (b := 24) (by omega)
  obtain ⟨_, s1, h1, hm⟩ := step_bind hm
  rw [(SvmStep.ok.inj h1).2.symm] at hm
  obtain ⟨_, s2, h2, hm⟩ := step_bind hm
  have ⟨hM2, hS2⟩ := rawStoreU64_fr (d := d) hFit (by omega) (by omega) _ _ h2
  obtain ⟨_, s3, h3, hm⟩ := step_bind hm
  rw [(SvmStep.ok.inj h3).2.symm] at hm
  obtain ⟨_, s4, h4, hm⟩ := step_bind hm
  have ⟨hM4, hS4⟩ := rawStoreU64_fr (d := d) hFit (by omega) (by omega) _ _ h4
  obtain ⟨_, s5, h5, hm⟩ := step_bind hm
  rw [(SvmStep.ok.inj h5).2.symm] at hm
  obtain ⟨_, s6, h6, hm⟩ := step_bind hm
  have ⟨hM6, hS6⟩ := rawStoreU64_fr (d := d) hFit (by omega) (by omega) _ _ h6
  obtain ⟨_, s7, h7, hm⟩ := step_bind hm
  rw [(SvmStep.ok.inj h7).2.symm] at hm
  have ⟨hM8, hS8⟩ := rawStoreU64_fr (d := d) hFit (by omega) (by omega) _ _ hm
  exact ⟨fun x hx => (hM8 x hx).trans ((hM6 x hx).trans ((hM4 x hx).trans (hM2 x hx))),
    hS8.trans (hS6.trans (hS4.trans hS2))⟩

private theorem seedMinEq_fr {d : Ptr} {lp perc : AccountView}
    (hFit : d.toNat + 1856 < 2 ^ 64) {s : SvmState} :
    ∀ a s', seedAmmMinEquity d lp perc s = .ok a s' →
      (∀ x : Ptr, ¬inSpanNat d 1856 x → s'.mem x = s.mem x) ∧ s'.stackSp = s.stackSp := by
  intro a s' hm
  unfold seedAmmMinEquity at hm
  obtain ⟨b1, s1, h1, hm⟩ := step_bind hm
  rw [ReadOnly.pubkeyEq' _ _ h1] at hm
  cases b1
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
    cases hm
    exact ⟨fun _ _ => rfl, rfl⟩
  · simp only [Bool.true_and] at hm
    obtain ⟨l, s2, h2, hm⟩ := step_bind hm
    rw [ReadOnly.dataLen _ h2] at hm
    split at hm
    · obtain ⟨mag, s3, h3, hm⟩ := step_bind hm
      rw [ReadOnly.loadU32 _ _ h3] at hm
      split at hm
      · obtain ⟨cap, s4, h4, hm⟩ := step_bind hm
        rw [ReadOnly.loadU64 _ _ h4] at hm
        obtain ⟨lmm, s5, h5, hm⟩ := step_bind hm
        rw [ReadOnly.loadU64 _ _ h5] at hm
        exact storeU64_fr AmmOff.minEquity hFit (by decide) _ _ hm
      · cases hm
        exact ⟨fun _ _ => rfl, rfl⟩
    · cases hm
      exact ⟨fun _ _ => rfl, rfl⟩

private theorem frameSp_bind_assoc_eq {α β γ : Type} {m : SolanaM α} {f : α → SolanaM γ}
    {f' : α → SolanaM β} {g : β → SolanaM γ}
    {s0 s : SvmState} {d : Ptr}
    (hFr : memClkOrCtx s0 s d)
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hm : ∀ a s', m s = .ok a s' →
      (∀ x : Ptr, ¬inSpanNat d 1856 x → s'.mem x = s.mem x) ∧ s'.stackSp = s.stackSp)
    (hfg : ∀ a s', memClkOrCtx s0 s' d → s'.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      f a s' = (f' a >>= g) s') :
    (m >>= f) s = ((m >>= f') >>= g) s :=
  bind_assoc_eq fun a s' h =>
    let ⟨hM, hEq⟩ := hm a s' h
    hfg a s' (fun x hx => (hM x (fun hIn => hx (Or.inr hIn))).trans (hFr x hx)) (hEq ▸ hSp)

private theorem init_chunk4_eq {β : Type} {d lpPflAcc percProg : Ptr} {s0 s : SvmState}
    {baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps
      cooldownSlots curSlot : UInt64}
    {paused nMkts8 : UInt8}
    {crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots : UInt16}
    {k : SolanaM Unit} {r : β} {g : β → SolanaM Unit}
    (hFit : d.toNat + 1856 < 2 ^ 64)
    (hFr : memClkOrCtx s0 s d)
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hEnd : ∀ sMid, g r sMid = k (flattenMem s0 d sMid)) :
    (do
      storeU32 d AmmOff.magic MAGIC_MRET
      storeU32 d AmmOff.status 0
      storeU64 d AmmOff.cooldownSlots cooldownSlots
      storeU64 d AmmOff.startSlot     curSlot
      storeU64 d AmmOff.lastRewardSlot curSlot
      seedAmmMinEquity d lpPflAcc percProg
      pubkeyCopy (d + AmmOff.lpPfl)          (AccountView.keyPtr lpPflAcc)
      pubkeyCopy (d + AmmOff.percolatorProg) (AccountView.keyPtr percProg)
      storeU64 d AmmOff.baseSpreadBps     baseSpreadBps
      storeU64 d AmmOff.reduceSpreadBps   reduceSpreadBps
      storeU64 d AmmOff.maxSkewBps        maxSkewBps
      storeU8  d AmmOff.paused            paused
      storeU8  d AmmOff.allowedCount      nMkts8
      storeU16 d AmmOff.crossBetaBps      crossBetaBps
      storeU16 d AmmOff.toxicFlowMaxBps   toxicFlowMaxBps
      storeU16 d AmmOff.basisSurchargeBps basisSurchargeBps
      storeU64 d AmmOff.impactBps         impactBps
      storeU64 d AmmOff.confMultBps       confMultBps
      storeU64 d AmmOff.maxUtilBps        maxUtilBps
      storeU16 d AmmOff.quadImpactBps     quadImpactBps
      storeU16 d AmmOff.volMultBps        volMultBps
      storeU16 d AmmOff.ewmaDecaySlots    ewmaDecaySlots
      k) s =
    ((do
      storeU32 d AmmOff.magic MAGIC_MRET
      storeU32 d AmmOff.status 0
      storeU64 d AmmOff.cooldownSlots cooldownSlots
      storeU64 d AmmOff.startSlot     curSlot
      storeU64 d AmmOff.lastRewardSlot curSlot
      seedAmmMinEquity d lpPflAcc percProg
      pubkeyCopy (d + AmmOff.lpPfl)          (AccountView.keyPtr lpPflAcc)
      pubkeyCopy (d + AmmOff.percolatorProg) (AccountView.keyPtr percProg)
      storeU64 d AmmOff.baseSpreadBps     baseSpreadBps
      storeU64 d AmmOff.reduceSpreadBps   reduceSpreadBps
      storeU64 d AmmOff.maxSkewBps        maxSkewBps
      storeU8  d AmmOff.paused            paused
      storeU8  d AmmOff.allowedCount      nMkts8
      storeU16 d AmmOff.crossBetaBps      crossBetaBps
      storeU16 d AmmOff.toxicFlowMaxBps   toxicFlowMaxBps
      storeU16 d AmmOff.basisSurchargeBps basisSurchargeBps
      storeU64 d AmmOff.impactBps         impactBps
      storeU64 d AmmOff.confMultBps       confMultBps
      storeU64 d AmmOff.maxUtilBps        maxUtilBps
      storeU16 d AmmOff.quadImpactBps     quadImpactBps
      storeU16 d AmmOff.volMultBps        volMultBps
      storeU16 d AmmOff.ewmaDecaySlots    ewmaDecaySlots
      pure r) >>= g) s := by
  refine frameSp_bind_assoc_eq hFr hSp (storeU32_fr AmmOff.magic hFit (by decide)) fun _ s1 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU32_fr AmmOff.status hFit (by decide)) fun _ s2 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU64_fr AmmOff.cooldownSlots hFit (by decide)) fun _ s3 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU64_fr AmmOff.startSlot hFit (by decide)) fun _ s4 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU64_fr AmmOff.lastRewardSlot hFit (by decide)) fun _ s5 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (seedMinEq_fr hFit) fun _ s6 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (pubkeyCopy_fr AmmOff.lpPfl hFit (by decide)) fun _ s7 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (pubkeyCopy_fr AmmOff.percolatorProg hFit (by decide)) fun _ s8 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU64_fr AmmOff.baseSpreadBps hFit (by decide)) fun _ s9 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU64_fr AmmOff.reduceSpreadBps hFit (by decide)) fun _ s10 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU64_fr AmmOff.maxSkewBps hFit (by decide)) fun _ s11 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU8_fr AmmOff.paused hFit (by decide)) fun _ s12 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU8_fr AmmOff.allowedCount hFit (by decide)) fun _ s13 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU16_fr AmmOff.crossBetaBps hFit (by decide)) fun _ s14 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU16_fr AmmOff.toxicFlowMaxBps hFit (by decide)) fun _ s15 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU16_fr AmmOff.basisSurchargeBps hFit (by decide)) fun _ s16 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU64_fr AmmOff.impactBps hFit (by decide)) fun _ s17 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU64_fr AmmOff.confMultBps hFit (by decide)) fun _ s18 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU64_fr AmmOff.maxUtilBps hFit (by decide)) fun _ s19 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU16_fr AmmOff.quadImpactBps hFit (by decide)) fun _ s20 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU16_fr AmmOff.volMultBps hFit (by decide)) fun _ s21 hFr hSp => ?_
  refine frameSp_bind_assoc_eq hFr hSp (storeU16_fr AmmOff.ewmaDecaySlots hFit (by decide)) fun _ sMid hFr _ => ?_
  change k sMid = g r sMid
  rw [hEnd sMid, flattenMem_eq_of_frame hFr]

private def initPart4 (ctx lpPflAcc percProg feed0 : Ptr) (ix : LeanSVM.ByteSlice)
    (paused nMkts8 : UInt8)
    (baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps : UInt64)
    (crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots : UInt16)
    (cooldownSlots curSlot : UInt64) : SolanaM Unit := do
  let nMkts := nMkts8.toUInt64
  let d := AccountView.dataPtr ctx
  storeU32 d AmmOff.magic MAGIC_MRET
  storeU32 d AmmOff.status 0
  storeU64 d AmmOff.cooldownSlots cooldownSlots
  storeU64 d AmmOff.startSlot     curSlot
  storeU64 d AmmOff.lastRewardSlot curSlot
  seedAmmMinEquity d lpPflAcc percProg
  pubkeyCopy (d + AmmOff.lpPfl)          (AccountView.keyPtr lpPflAcc)
  pubkeyCopy (d + AmmOff.percolatorProg) (AccountView.keyPtr percProg)
  storeU64 d AmmOff.baseSpreadBps     baseSpreadBps
  storeU64 d AmmOff.reduceSpreadBps   reduceSpreadBps
  storeU64 d AmmOff.maxSkewBps        maxSkewBps
  storeU8  d AmmOff.paused            paused
  storeU8  d AmmOff.allowedCount      nMkts8
  storeU16 d AmmOff.crossBetaBps      crossBetaBps
  storeU16 d AmmOff.toxicFlowMaxBps   toxicFlowMaxBps
  storeU16 d AmmOff.basisSurchargeBps basisSurchargeBps
  storeU64 d AmmOff.impactBps         impactBps
  storeU64 d AmmOff.confMultBps       confMultBps
  storeU64 d AmmOff.maxUtilBps        maxUtilBps
  storeU16 d AmmOff.quadImpactBps     quadImpactBps
  storeU16 d AmmOff.volMultBps        volMultBps
  storeU16 d AmmOff.ewmaDecaySlots    ewmaDecaySlots
  initAmmMarketsLoop d ix.ptr (AccountView.keyPtr percProg) feed0 0 nMkts

private def initPart4Pre (ctx lpPflAcc percProg feed0 : Ptr) (ix : LeanSVM.ByteSlice)
    (paused nMkts8 : UInt8)
    (baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps : UInt64)
    (crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots : UInt16)
    (cooldownSlots curSlot : UInt64) : SolanaM (Ptr × Ptr × Ptr × Ptr × UInt64) := do
  let nMkts := nMkts8.toUInt64
  let d := AccountView.dataPtr ctx
  storeU32 d AmmOff.magic MAGIC_MRET
  storeU32 d AmmOff.status 0
  storeU64 d AmmOff.cooldownSlots cooldownSlots
  storeU64 d AmmOff.startSlot     curSlot
  storeU64 d AmmOff.lastRewardSlot curSlot
  seedAmmMinEquity d lpPflAcc percProg
  pubkeyCopy (d + AmmOff.lpPfl)          (AccountView.keyPtr lpPflAcc)
  pubkeyCopy (d + AmmOff.percolatorProg) (AccountView.keyPtr percProg)
  storeU64 d AmmOff.baseSpreadBps     baseSpreadBps
  storeU64 d AmmOff.reduceSpreadBps   reduceSpreadBps
  storeU64 d AmmOff.maxSkewBps        maxSkewBps
  storeU8  d AmmOff.paused            paused
  storeU8  d AmmOff.allowedCount      nMkts8
  storeU16 d AmmOff.crossBetaBps      crossBetaBps
  storeU16 d AmmOff.toxicFlowMaxBps   toxicFlowMaxBps
  storeU16 d AmmOff.basisSurchargeBps basisSurchargeBps
  storeU64 d AmmOff.impactBps         impactBps
  storeU64 d AmmOff.confMultBps       confMultBps
  storeU64 d AmmOff.maxUtilBps        maxUtilBps
  storeU16 d AmmOff.quadImpactBps     quadImpactBps
  storeU16 d AmmOff.volMultBps        volMultBps
  storeU16 d AmmOff.ewmaDecaySlots    ewmaDecaySlots
  pure (d, ix.ptr, AccountView.keyPtr percProg, feed0, nMkts)

private def initPart3 (n : UInt64) (ctx : Ptr) (ix : LeanSVM.ByteSlice) (lpPflAcc percProg feed0 : Ptr)
    (paused nMkts8 : UInt8) : SolanaM Unit := do
  let nMkts             := nMkts8.toUInt64
  SolanaM.require (paused <= 1 && nMkts >= 1 && nMkts <= MAX_LEGS) PErr.invalidParams
  SolanaM.require (n >= 3 + nMkts * 3 && ix.len >= 64 + nMkts * 80) Err.invalidInstructionData
  let baseSpreadBps     ← loadU64 ix.ptr 4
  let reduceSpreadBps   ← loadU64 ix.ptr 12
  let maxSkewBps        ← loadU64 ix.ptr 20
  let impactBps         ← loadU64 ix.ptr 28
  let confMultBps       ← loadU64 ix.ptr 36
  let maxUtilBps        ← loadU64 ix.ptr 44
  let crossBetaBps      ← loadU16 ix.ptr 52
  let toxicFlowMaxBps   ← loadU16 ix.ptr 54
  let basisSurchargeBps ← loadU16 ix.ptr 56
  let quadImpactBps     ← loadU16 ix.ptr 58
  let volMultBps        ← loadU16 ix.ptr 60
  let ewmaDecaySlots    ← loadU16 ix.ptr 62
  let cross64 := crossBetaBps.toUInt64
  let tox64   := toxicFlowMaxBps.toUInt64
  let bas64   := basisSurchargeBps.toUInt64
  let quad64  := quadImpactBps.toUInt64
  let vol64   := volMultBps.toUInt64
  SolanaM.require (baseSpreadBps >= 1 && reduceSpreadBps <= baseSpreadBps && baseSpreadBps <= BPS_DEN &&
                   cross64 <= baseSpreadBps &&
                   maxSkewBps <= BPS_DEN &&
                   maxSkewBps + cross64 <= baseSpreadBps + reduceSpreadBps &&
                   impactBps <= BPS_DEN && quad64 <= BPS_DEN &&
                   tox64 <= BPS_DEN && bas64 <= 50_000 && vol64 <= 50_000 &&
                   confMultBps >= 10_000 && confMultBps <= 50_000 &&
                   maxUtilBps >= 1 && maxUtilBps <= 20_000) PErr.invalidParams
  let cooldownSlots ← ammOptIxU64 ix (64 + nMkts * 80 + 8) (64 + nMkts * 80)
  SolanaM.require (cooldownSlots <= MAX_AMM_COOLDOWN) PErr.invalidParams
  let curSlot ← getClockSlot
  CPI.zeroWords (AccountView.dataPtr ctx) 0 (AmmOff.size >>> 3)
  initPart4 ctx lpPflAcc percProg feed0 ix paused nMkts8
    baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps
    crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots
    cooldownSlots curSlot

private def initPart3Pre (n : UInt64) (ctx : Ptr) (ix : LeanSVM.ByteSlice)
    (lpPflAcc percProg feed0 : Ptr) (paused nMkts8 : UInt8) :
    SolanaM (Ptr × Ptr × Ptr × Ptr × UInt64) := do
  let nMkts             := nMkts8.toUInt64
  SolanaM.require (paused <= 1 && nMkts >= 1 && nMkts <= MAX_LEGS) PErr.invalidParams
  SolanaM.require (n >= 3 + nMkts * 3 && ix.len >= 64 + nMkts * 80) Err.invalidInstructionData
  let baseSpreadBps     ← loadU64 ix.ptr 4
  let reduceSpreadBps   ← loadU64 ix.ptr 12
  let maxSkewBps        ← loadU64 ix.ptr 20
  let impactBps         ← loadU64 ix.ptr 28
  let confMultBps       ← loadU64 ix.ptr 36
  let maxUtilBps        ← loadU64 ix.ptr 44
  let crossBetaBps      ← loadU16 ix.ptr 52
  let toxicFlowMaxBps   ← loadU16 ix.ptr 54
  let basisSurchargeBps ← loadU16 ix.ptr 56
  let quadImpactBps     ← loadU16 ix.ptr 58
  let volMultBps        ← loadU16 ix.ptr 60
  let ewmaDecaySlots    ← loadU16 ix.ptr 62
  let cross64 := crossBetaBps.toUInt64
  let tox64   := toxicFlowMaxBps.toUInt64
  let bas64   := basisSurchargeBps.toUInt64
  let quad64  := quadImpactBps.toUInt64
  let vol64   := volMultBps.toUInt64
  SolanaM.require (baseSpreadBps >= 1 && reduceSpreadBps <= baseSpreadBps && baseSpreadBps <= BPS_DEN &&
                   cross64 <= baseSpreadBps &&
                   maxSkewBps <= BPS_DEN &&
                   maxSkewBps + cross64 <= baseSpreadBps + reduceSpreadBps &&
                   impactBps <= BPS_DEN && quad64 <= BPS_DEN &&
                   tox64 <= BPS_DEN && bas64 <= 50_000 && vol64 <= 50_000 &&
                   confMultBps >= 10_000 && confMultBps <= 50_000 &&
                   maxUtilBps >= 1 && maxUtilBps <= 20_000) PErr.invalidParams
  let cooldownSlots ← ammOptIxU64 ix (64 + nMkts * 80 + 8) (64 + nMkts * 80)
  SolanaM.require (cooldownSlots <= MAX_AMM_COOLDOWN) PErr.invalidParams
  let curSlot ← getClockSlot
  initPart4Pre ctx lpPflAcc percProg feed0 ix paused nMkts8
    baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps
    crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots
    cooldownSlots curSlot

private def initPart2 (n : UInt64) (ctx : Ptr) (ix : LeanSVM.ByteSlice)
    (progId lpPflAcc percProg feed0 : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU32 (AccountView.dataPtr ctx) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (!(← ammPubkeyIsZero (AccountView.keyPtr lpPflAcc))) PErr.invalidParams
  SolanaM.require (← AccountView.isExecutable percProg) PErr.invalidParams
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) PErr.invalidParams
  let paused ← loadU8 ix.ptr 1
  let nMkts8 ← loadU8 ix.ptr 2
  initPart3 n ctx ix lpPflAcc percProg feed0 paused nMkts8

private def initPart2Pre (n : UInt64) (ctx : Ptr) (ix : LeanSVM.ByteSlice)
    (progId lpPflAcc percProg feed0 : Ptr) : SolanaM (Ptr × Ptr × Ptr × Ptr × UInt64) := do
  SolanaM.require ((← loadU32 (AccountView.dataPtr ctx) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (!(← ammPubkeyIsZero (AccountView.keyPtr lpPflAcc))) PErr.invalidParams
  SolanaM.require (← AccountView.isExecutable percProg) PErr.invalidParams
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) PErr.invalidParams
  let paused ← loadU8 ix.ptr 1
  let nMkts8 ← loadU8 ix.ptr 2
  initPart3Pre n ctx ix lpPflAcc percProg feed0 paused nMkts8

theorem handleInitOracleAmm_eq_fast {input ctx : Ptr} {s : SvmState}
    (hFit : (dataPtr ctx).toNat + 1856 < 2 ^ 64)
    (hAbove : STACK_MEM_HI.toNat ≤ (dataPtr ctx).toNat)
    (hLo : 41 ≤ s.stackSp.toNat) (hSpNe : s.stackSp - 40 ≠ 0)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hZero : ∀ x : Ptr, inSpanNat (dataPtr ctx) 1856 x → s.mem x = 0)
    (hParse : ∀ r s', Input.parseIxOnly input s = .ok r s' → r.2.1 = ctx ∧ s' = s) :
    handleInitOracleAmm input s = handleInitOracleAmmFast s input s := by
  have hL : handleInitOracleAmm input s =
      (do
        let (n, ctx', ix, progId) ← Input.parseIxOnly input
        SolanaM.require (n >= 6 && ix.len >= 64) Err.invalidInstructionData
        let lpPflAcc ← AccountView.nextCursor ctx'
        let percProg ← AccountView.nextCursor lpPflAcc
        let feed0    ← AccountView.nextCursor percProg
        SolanaM.require ((← rawLoadU8 ctx') == ABI.nonDupMarker &&
                         (← rawLoadU8 lpPflAcc) == ABI.nonDupMarker &&
                         (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
        SolanaM.require (← AccountView.isSigner ctx') Err.missingRequiredSignature
        SolanaM.require (← AccountView.isWritable ctx') Err.invalidAccountData
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx') progId) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen ctx') == AmmOff.size) Err.invalidAccountData
        initPart2 n ctx' ix progId lpPflAcc percProg feed0) s := rfl
  have hR : handleInitOracleAmmFast s input s =
      ((do
        let (n, ctx', ix, progId) ← Input.parseIxOnly input
        SolanaM.require (n >= 6 && ix.len >= 64) Err.invalidInstructionData
        let lpPflAcc ← AccountView.nextCursor ctx'
        let percProg ← AccountView.nextCursor lpPflAcc
        let feed0    ← AccountView.nextCursor percProg
        SolanaM.require ((← rawLoadU8 ctx') == ABI.nonDupMarker &&
                         (← rawLoadU8 lpPflAcc) == ABI.nonDupMarker &&
                         (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
        SolanaM.require (← AccountView.isSigner ctx') Err.missingRequiredSignature
        SolanaM.require (← AccountView.isWritable ctx') Err.invalidAccountData
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx') progId) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen ctx') == AmmOff.size) Err.invalidAccountData
        initPart2Pre n ctx' ix progId lpPflAcc percProg feed0) >>= aInitFastPost s) s := rfl
  rw [hL, hR]
  refine init_chunk1_eq hParse fun n ix progId lpPflAcc percProg feed0 => ?_
  unfold initPart2 initPart2Pre
  refine init_chunk2_eq fun paused nMkts8 => ?_
  unfold initPart3 initPart3Pre
  refine init_chunk3_eq hFit hAbove hLo hSpNe hHi hZero
    fun baseSpreadBps reduceSpreadBps maxSkewBps impactBps confMultBps maxUtilBps
      crossBetaBps toxicFlowMaxBps basisSurchargeBps quadImpactBps volMultBps ewmaDecaySlots
      cooldownSlots curSlot sClk hClkFr hSpClk => ?_
  unfold initPart4 initPart4Pre
  exact init_chunk4_eq hFit hClkFr hSpClk (fun _ => rfl)

theorem byteArrayRead_replicate_zero (n k : Nat) (hk : k < n) :
    byteArrayRead ⟨⟨List.replicate n 0⟩⟩ k = 0 := by
  unfold byteArrayRead
  have hSz : (ByteArray.mk ⟨List.replicate n 0⟩).size = n := by
    change (List.replicate n 0).length = n
    exact List.length_replicate
  have hk' : k < (ByteArray.mk ⟨List.replicate n 0⟩).size := by
    rw [hSz]
    exact hk
  simp only [hk', ↓reduceDIte]
  exact List.getElem_replicate (by
    rw [List.length_replicate]
    exact hk)

end Percolator.Matchers.Proofs
