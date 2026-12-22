import LeanSVM.Svm.DeclExt

/-!
# Percolator.Audit.ExitStep

Generic per-opcode exit / settlement `iff` specification (`ExitStepIff`) for `percolator-lean#330`
(B1), covering:
- non-CPI `VerifiedHandlerN` handlers (`eff := none`),
- self-authority (`auth = src`) SPL Token v1 and dynamic SPL v1 / Token-2022 165B / 170B
  `ImmutableOwner` ATA `VerifiedCpiEffectHandler` / `VerifiedCpiClockHandler` handlers
  (natively supporting repeated `[vault, mint, dst, vault]` CPI accounts),
- per-op `roles : Fin n → DupRole` / `PrefixWithDup` account-list premises (no blanket
  `LocalTxSetup`) plus the explicit `DupViolates` alias-rejection arm, and
- generic `ExitStepIff.toStage` (`DslLiveness.LivenessStage`) and `ExitStepIff.ledgerVC`
  (`DslLedger`) corollaries.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiEffectExt
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplSelfAuth
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.DslLedger
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward

/-! ### 1. Token Flavor, Program Dispatch, and Per-Op `PrefixWithDup` / `DupViolates` -/

/-- Token CPI runtime flavor (`#330` B1/B2 parameter). -/
inductive TokenFlavor where
  | classic
  | token2022
  deriving DecidableEq, Repr

/-- Underlying `VerifyCpiHandler` for a `TokenFlavor`. -/
def TokenFlavor.handler : TokenFlavor → VerifyCpiHandler
  | .classic   => defaultCpiHandler
  | .token2022 => token2022CpiHandler

/-- Compiled program entrypoint paired with its CPI runtime handler. -/
structure ProgramDispatch where
  entrypoint : Ptr → SolanaM Unit
  cpiHandler : VerifyCpiHandler := defaultCpiHandler

/-- Raw `SvmStep Unit` returned by executing `P.entrypoint` on serialized transaction
    `(c, pid, ms, sg, ix)`. -/
abbrev ProgramDispatch.exec (P : ProgramDispatch) (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : SvmStep Unit :=
  P.entrypoint ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid P.cpiHandler)

/-- Boolean success status of `P` on `(c, pid, ms, sg, ix)`. -/
abbrev ProgramDispatch.ok (P : ProgramDispatch) (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (P.exec c pid ms sg ix)

/-- Committed chain state after executing `P` on `(c, pid, ms, sg, ix)`. -/
abbrev ProgramDispatch.run (P : ProgramDispatch) (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Chain :=
  commitStep c ⟨pid, ms, sg⟩ (P.exec c pid ms sg ix)

/-- Per-op key validity predicate on the `n`-account prefix of `ms` for `roles : Fin n → DupRole`:
    - every `.distinct` slot differs in key from all earlier prefix slots,
    - every `.dupOf prev` slot has `prev < i` and either has a fresh key or matches `ms[prev].key`. -/
def RolesAccept {n : Nat} (roles : Fin n → DupRole) (ms : List TxAccMeta) (hLen : n ≤ ms.length) :
    Prop :=
  ∀ i : Fin n, match roles i with
    | .distinct => ∀ j : Fin n, j.val < i.val →
        (ms[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).key ≠
        (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt hLen)).key
    | .dupOf prev => ∃ hp : prev < i.val,
        ∀ j : Fin n, j.val < i.val →
          (ms[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).key =
          (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt hLen)).key →
          (ms[prev]'(Nat.lt_of_lt_of_le (Nat.lt_trans hp i.isLt) hLen)).key =
          (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt hLen)).key

/-- Per-op account-list setup (`#200` section 4): Agave serialization bounds, `n ≤ ms.length`,
    and `RolesAccept roles ms`. Leaves trailing accounts and declared `.dupOf` aliases unconstrained. -/
structure PrefixWithDup (n : Nat) (roles : Fin n → DupRole)
    (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) : Prop where
  bounds : AgaveTxBounds c ms sg ix
  lenLe  : n ≤ ms.length
  valid  : RolesAccept roles ms lenLe

/-- Canonical `TxSlotBundle` attached to `PrefixWithDup`. -/
abbrev PrefixWithDup.slots {n : Nat} {roles : Fin n → DupRole}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : PrefixWithDup n roles c ms sg ix pid) : TxSlotBundle c ms sg ix pid ms.length :=
  canonical S.bounds pid

/-- Construct `PrefixWithDup n (fun _ => .distinct)` from `StrictInput.Prefix n` + `n ≤ ms.length`. -/
theorem PrefixWithDup.ofStrict {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : StrictInput.Prefix n c ms sg ix pid)
    (hLen : n ≤ ms.length) : PrefixWithDup n (fun _ => .distinct) c ms sg ix pid where
  bounds := S.bounds
  lenLe := hLen
  valid := fun i j hj => by
    have hNe := List.pairwise_iff_getElem.mp S.unique j.val i.val
      (by simp only [List.length_map, List.length_take]
          omega)
      (by simp only [List.length_map, List.length_take]
          omega) hj
    simpa only [List.getElem_map, List.getElem_take] using hNe

/-- Extract `StrictInput.Prefix n` from `PrefixWithDup n (fun _ => .distinct)`. -/
theorem PrefixWithDup.toStrict {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (S : PrefixWithDup n (fun _ => .distinct) c ms sg ix pid) :
    StrictInput.Prefix n c ms sg ix pid where
  bounds := S.bounds
  unique := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [List.length_map, List.length_take] at hi hj
    rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
    exact S.valid ⟨j, by omega⟩ ⟨i, by omega⟩ hlt

/-- Construct `PrefixWithDup n roles` from a legacy `LocalTxSetup` (for backward compatibility). -/
theorem PrefixWithDup.ofLocal {n : Nat} {roles : Fin n → DupRole} (hwf : DupRole.WellFormed roles)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (hLen : n ≤ ms.length) :
    PrefixWithDup n roles c ms sg ix pid where
  bounds := S.bounds
  lenLe := hLen
  valid := fun i => by
    have hwi := hwf i
    cases hri : roles i with
    | distinct =>
      intro j hj
      have hNe := List.pairwise_iff_getElem.mp S.keys j.val i.val
        (by
          simp
          omega)
        (by
          simp
          omega) hj
      simpa only [List.getElem_map] using hNe
    | dupOf prev =>
      rw [hri] at hwi
      rcases hwi with ⟨hp, _⟩
      refine ⟨hp, fun j hj hEq => ?_⟩
      exfalso
      have hNe := List.pairwise_iff_getElem.mp S.keys j.val i.val
        (by
          simp
          omega)
        (by
          simp
          omega) hj
      simp only [List.getElem_map] at hNe
      exact hNe hEq

/-- Resolve each prefix slot `i : Fin n` to its canonical non-duplicate slot in `Fin ms.length`:
    `.distinct` maps to `i`, while `.dupOf prev` maps to `prev` when `ms[i].key = ms[prev].key`
    and otherwise to `i`. -/
def resolvedSlotIdx {n : Nat} (roles : Fin n → DupRole) (ms : List TxAccMeta) (hLen : n ≤ ms.length) :
    Fin n → Fin ms.length :=
  fun i => match roles i with
    | .distinct => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hLen⟩
    | .dupOf prev =>
      if h : prev < i.val then
        let kI := (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt hLen)).key
        let kP := (ms[prev]'(Nat.lt_of_lt_of_le (Nat.lt_trans h i.isLt) hLen)).key
        if kI == kP then ⟨prev, Nat.lt_of_lt_of_le (Nat.lt_trans h i.isLt) hLen⟩
        else ⟨i.val, Nat.lt_of_lt_of_le i.isLt hLen⟩
      else ⟨i.val, Nat.lt_of_lt_of_le i.isLt hLen⟩

/-- For `roles = fun _ => .distinct`, `resolvedSlotIdx` is definitionally `prefixIndex`. -/
theorem resolvedSlotIdx_distinct_eq {n : Nat} (ms : List TxAccMeta) (hLen : n ≤ ms.length) :
    resolvedSlotIdx (fun _ : Fin n => .distinct) ms hLen = prefixIndex n hLen := rfl

private theorem findKeyIdx_none_iff (k : Pubkey) :
    ∀ (xs : List Pubkey), findKeyIdx k xs = none ↔ k ∉ xs
  | [] => by simp [findKeyIdx]
  | x :: rest => by
    unfold findKeyIdx
    by_cases hEq : x == k
    · simp [beq_iff_eq.mp hEq]
    · have hNe : x ≠ k := fun h => hEq (beq_iff_eq.mpr h)
      simp [hEq, Ne.symm hNe, findKeyIdx_none_iff k rest]

private theorem txAccSpecsAux_isDup_iff (c : Chain) (allMetas : List TxAccMeta) (sg : List Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta) {i : Nat} (hi : i < ms.length),
      ((txAccSpecsAux c allMetas sg seenRev ms)[i]'(txAccSpecsAux_length c allMetas sg ms seenRev ▸ hi)).isDup =
        true ↔
      (ms[i]'hi).key ∈ seenRev.reverse ++ (ms.take i).map TxAccMeta.key := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil =>
    intro i hi
    cases hi
  | cons m rest ih =>
    intro i hi
    cases i with
    | zero =>
      dsimp only [txAccSpecsAux]
      cases hf : findKeyIdx m.key seenRev.reverse with
      | none =>
        have hNot := (findKeyIdx_none_iff m.key seenRev.reverse).mp hf
        simp [hNot]
      | some idx =>
        have hNotNone : findKeyIdx m.key seenRev.reverse ≠ none := by simp [hf]
        have hMem : m.key ∈ seenRev.reverse :=
          Classical.byContradiction fun hN => hNotNone ((findKeyIdx_none_iff m.key seenRev.reverse).mpr hN)
        exact iff_of_true rfl (by simpa using hMem)
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      have hStep : (txAccSpecsAux c allMetas sg seenRev (m :: rest))[i' + 1]'(
            txAccSpecsAux_length c allMetas sg (m :: rest) seenRev ▸ hi) =
          (txAccSpecsAux c allMetas sg (m.key :: seenRev) rest)[i']'(
            txAccSpecsAux_length c allMetas sg rest (m.key :: seenRev) ▸ hi') := rfl
      rw [hStep, ih (m.key :: seenRev) hi']
      have hList : (m.key :: seenRev).reverse ++ (rest.take i').map TxAccMeta.key =
          seenRev.reverse ++ ((m :: rest).take (i' + 1)).map TxAccMeta.key := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hList]
      rfl

private theorem txAccSpecs_nonDup_of_fresh {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {i : Nat} (hi : i < ms.length)
    (hFresh : ∀ j, (hj : j < i) → (ms[j]'(Nat.lt_trans hj hi)).key ≠ (ms[i]'hi).key) :
    ((txAccSpecs c ms sg)[i]'(txAccSpecs_length c ms sg ▸ hi)).isDup = false := by
  apply Bool.eq_false_iff.mpr
  intro hDup
  have hMem := (txAccSpecsAux_isDup_iff c ms sg [] ms hi).mp hDup
  simp only [List.reverse_nil, List.nil_append, List.mem_map] at hMem
  rcases hMem with ⟨a, ha, hEq⟩
  rw [List.mem_iff_getElem] at ha
  rcases ha with ⟨j, hj, hGet⟩
  simp only [List.length_take] at hj
  have hjLt : j < i := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
  rw [List.getElem_take] at hGet
  exact hFresh j hjLt (hGet.symm ▸ hEq)

private theorem txAccSpecs_isDup_of_earlier_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {i j : Nat} (hj : j < i) (hi : i < ms.length)
    (hEq : (ms[j]'(Nat.lt_trans hj hi)).key = (ms[i]'hi).key) :
    ((txAccSpecs c ms sg)[i]'(txAccSpecs_length c ms sg ▸ hi)).isDup = true := by
  apply (txAccSpecsAux_isDup_iff c ms sg [] ms hi).mpr
  simp only [List.reverse_nil, List.nil_append, List.mem_map]
  refine ⟨ms[j]'(Nat.lt_trans hj hi), ?_, hEq⟩
  rw [List.mem_iff_getElem]
  refine ⟨j, ?_, ?_⟩
  · simp only [List.length_take]
    exact Nat.lt_min.mpr ⟨hj, Nat.lt_trans hj hi⟩
  · simp

theorem resolvedSlotIdx_nonDup {n : Nat} {roles : Fin n → DupRole} (hwf : DupRole.WellFormed roles)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : PrefixWithDup n roles c ms sg ix pid) (j : Fin n) :
    S.slots.nonDup (resolvedSlotIdx roles ms S.lenLe j) = true := by
  have hwj := hwf j
  have hvj := S.valid j
  cases hrj : roles j with
  | distinct =>
    simp only [resolvedSlotIdx, hrj] at hvj ⊢
    have hNd : ((txAccSpecs c ms sg)[j.val]'(txAccSpecs_length c ms sg ▸
        Nat.lt_of_lt_of_le j.isLt S.lenLe)).isDup = false :=
      txAccSpecs_nonDup_of_fresh (Nat.lt_of_lt_of_le j.isLt S.lenLe)
        (fun k hk => hvj ⟨k, Nat.lt_trans hk j.isLt⟩ hk)
    simp only [PrefixWithDup.slots, canonical, hNd, Bool.not_false]
  | dupOf prev =>
    simp only [resolvedSlotIdx, hrj] at hwj hvj ⊢
    rcases hwj with ⟨hp, hPrevDist⟩
    rcases hvj with ⟨_, hDupCond⟩
    simp only [hp, ↓reduceDIte]
    by_cases hEq : (ms[j.val]'(Nat.lt_of_lt_of_le j.isLt S.lenLe)).key =
        (ms[prev]'(Nat.lt_of_lt_of_le (Nat.lt_trans hp j.isLt) S.lenLe)).key
    · simp only [beq_iff_eq, hEq, ↓reduceIte]
      have hvp := S.valid ⟨prev, Nat.lt_trans hp j.isLt⟩
      simp only [hPrevDist] at hvp
      have hNd : ((txAccSpecs c ms sg)[prev]'(txAccSpecs_length c ms sg ▸
          Nat.lt_of_lt_of_le (Nat.lt_trans hp j.isLt) S.lenLe)).isDup = false :=
        txAccSpecs_nonDup_of_fresh (Nat.lt_of_lt_of_le (Nat.lt_trans hp j.isLt) S.lenLe)
          (fun k hk => hvp ⟨k, Nat.lt_trans hk (Nat.lt_trans hp j.isLt)⟩ hk)
      simp only [PrefixWithDup.slots, canonical, hNd, Bool.not_false]
    · have hBeq : ((ms[j.val]'(Nat.lt_of_lt_of_le j.isLt S.lenLe)).key ==
          (ms[prev]'(Nat.lt_of_lt_of_le (Nat.lt_trans hp j.isLt) S.lenLe)).key) = false :=
        beq_false_of_ne hEq
      have hNd : ((txAccSpecs c ms sg)[j.val]'(txAccSpecs_length c ms sg ▸
          Nat.lt_of_lt_of_le j.isLt S.lenLe)).isDup = false :=
        txAccSpecs_nonDup_of_fresh (Nat.lt_of_lt_of_le j.isLt S.lenLe) fun k hk hEqK =>
          hEq (hDupCond ⟨k, Nat.lt_trans hk j.isLt⟩ hk hEqK).symm
      simp [hBeq, PrefixWithDup.slots, canonical, hNd]

/-- Account key at `resolvedSlotIdx roles ms hLen i` equals `(ms[i]).key`. -/
theorem resolvedSlotIdx_key {n : Nat} (roles : Fin n → DupRole) (ms : List TxAccMeta)
    (hLen : n ≤ ms.length) (i : Fin n) :
    (ms[(resolvedSlotIdx roles ms hLen i).val]'(resolvedSlotIdx roles ms hLen i).isLt).key =
      (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt hLen)).key := by
  cases hr : roles i with
  | distinct => simp [resolvedSlotIdx, hr]
  | dupOf prev =>
    simp only [resolvedSlotIdx, hr]
    split
    · split
      · next hBeq => exact (beq_iff_eq.mp hBeq).symm
      · rfl
    · rfl

/-- Alias-violation predicate for `roles : Fin n → DupRole`: either a `.distinct` slot `j`
    duplicates an earlier prefix slot `i < j`, or a `.dupOf prev` slot `j` duplicates an earlier
    slot `i < j` while differing from its declared target `prev` (so `parsePrefixStrict` and
    `parsePrefixWithDup` reject). -/
def DupViolates {n : Nat} (roles : Fin n → DupRole) (ms : List TxAccMeta) : Prop :=
  ∃ (hLen : n ≤ ms.length) (i j : Fin n),
    i.val < j.val ∧
    (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt hLen)).key =
      (ms[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).key ∧
    match roles j with
    | .distinct => True
    | .dupOf prev =>
      ∃ (hp : prev < j.val),
        (ms[prev]'(Nat.lt_of_lt_of_le (Nat.lt_trans hp j.isLt) hLen)).key ≠
        (ms[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).key

/-- When `roles = fun _ => .distinct`, `DupViolates` reduces to `n ≤ ms.length ∧ StrictInput.Aliased n ms`. -/
theorem dupViolates_iff_aliased_distinct {n : Nat} {ms : List TxAccMeta} :
    DupViolates (fun _ : Fin n => .distinct) ms ↔ n ≤ ms.length ∧ StrictInput.Aliased n ms := by
  constructor
  · rintro ⟨hLen, i, j, hlt, hEq, _⟩
    refine ⟨hLen, fun hNd => ?_⟩
    have hNe := List.pairwise_iff_getElem.mp hNd i.val j.val
      (by simp only [List.length_map, List.length_take]
          omega)
      (by simp only [List.length_map, List.length_take]
          omega) hlt
    simp only [List.getElem_map, List.getElem_take] at hNe
    exact hNe hEq
  · rintro ⟨hLen, hAl⟩
    refine ⟨hLen, ?_⟩
    refine Classical.byContradiction fun hNo => hAl ?_
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [List.length_map, List.length_take] at hi hj
    rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
    intro hEq
    exact hNo ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hlt, hEq, trivial⟩

/-- Exhaustiveness for well-formed `roles`: every `ms` of length `≥ n` is either accepted by
    `RolesAccept roles ms hLen` or rejected by `DupViolates roles ms`. -/
theorem rolesAccept_or_dupViolates {n : Nat} {roles : Fin n → DupRole}
    (hwf : DupRole.WellFormed roles) {ms : List TxAccMeta} (hLen : n ≤ ms.length) :
    RolesAccept roles ms hLen ∨ DupViolates roles ms := by
  by_cases hAcc : RolesAccept roles ms hLen
  · exact Or.inl hAcc
  · right
    refine ⟨hLen, ?_⟩
    refine Classical.byContradiction fun hNo => hAcc fun j => ?_
    have hwfj := hwf j
    cases hrj : roles j with
    | distinct =>
      intro i hij hEq
      exact hNo ⟨i, j, hij, hEq, by simp [hrj]⟩
    | dupOf prev =>
      rw [hrj] at hwfj
      rcases hwfj with ⟨hp, _⟩
      refine ⟨hp, fun i hij hEq => Classical.byContradiction fun hNe => ?_⟩
      exact hNo ⟨i, j, hij, hEq, by
        simp only [hrj]
        exact ⟨hp, hNe⟩⟩

/-- Under `DupViolates roles ms`, the violating slot `j` has `isDup = true` in `txAccSpecs c ms sg`,
    and if `roles j = .dupOf prev` then `(ms[prev]).key ≠ (ms[j]).key`. -/
theorem dupViolates_isDup {n : Nat} {roles : Fin n → DupRole} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} (hV : DupViolates roles ms) :
    ∃ (hLen : n ≤ ms.length) (j : Fin n),
      ((txAccSpecs c ms sg)[j.val]'(txAccSpecs_length c ms sg ▸
        Nat.lt_of_lt_of_le j.isLt hLen)).isDup = true ∧
      match roles j with
      | .distinct => True
      | .dupOf prev =>
        ∃ (hp : prev < j.val),
          (ms[prev]'(Nat.lt_of_lt_of_le (Nat.lt_trans hp j.isLt) hLen)).key ≠
          (ms[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).key := by
  obtain ⟨hLen, i, j, hlt, hEq, hRole⟩ := hV
  exact ⟨hLen, j,
    txAccSpecs_isDup_of_earlier_eq hlt (Nat.lt_of_lt_of_le j.isLt hLen) hEq, hRole⟩

/-- Minimal resolved-slot distinctness required by SPL self-authority theorems (`#330` B1). -/
def SplPinnedDistinct {n m : Nat} (idx : Fin n → Fin m) (first second : Fin n)
    (splAccts cleanAccts : List (Fin n)) : Prop :=
  idx first ≠ idx second ∧
  (splAccts.map idx).Nodup ∧
  ∀ a ∈ cleanAccts, idx a ≠ idx first ∧ idx a ≠ idx second

private theorem resolvedSlotIdx_val_eq {n : Nat} {roles : Fin n → DupRole}
    {ms : List TxAccMeta} (hLen : n ≤ ms.length) (a : Fin n) :
    (resolvedSlotIdx roles ms hLen a).val = a.val ∨
    ∃ prev, roles a = .dupOf prev ∧ (resolvedSlotIdx roles ms hLen a).val = prev := by
  cases hra : roles a with
  | distinct => exact Or.inl (by simp [resolvedSlotIdx, hra])
  | dupOf prev =>
    simp only [resolvedSlotIdx, hra]
    split
    · split
      · exact Or.inr ⟨prev, rfl, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl

/-- Pairwise distinctness of `resolvedSlotIdx` from static role separation (allows unrelated
    `.dupOf` aliases elsewhere in `roles`). -/
theorem resolvedSlotIdx_ne_of_roles {n : Nat} {roles : Fin n → DupRole}
    {ms : List TxAccMeta} (hLen : n ≤ ms.length) {a b : Fin n} (hNe : a ≠ b)
    (ha : ∀ prev, roles a = .dupOf prev → prev ≠ b.val)
    (hb : ∀ prev, roles b = .dupOf prev → prev ≠ a.val)
    (hab : ∀ pa pb, roles a = .dupOf pa → roles b = .dupOf pb → pa ≠ pb) :
    resolvedSlotIdx roles ms hLen a ≠ resolvedSlotIdx roles ms hLen b := by
  intro hEq
  have hVal := congrArg Fin.val hEq
  rcases resolvedSlotIdx_val_eq hLen a with hA | ⟨pa, hra, hPa⟩
  · rcases resolvedSlotIdx_val_eq hLen b with hB | ⟨pb, hrb, hPb⟩
    · exact hNe (Fin.ext (hA.symm.trans (hVal.trans hB)))
    · exact hb pb hrb (hPb.symm.trans (hVal.symm.trans hA))
  · rcases resolvedSlotIdx_val_eq hLen b with hB | ⟨pb, hrb, hPb⟩
    · exact ha pa hra (hPa.symm.trans (hVal.trans hB))
    · exact hab pa pb hra hrb (hPa.symm.trans (hVal.trans hPb))

/-! ### 2. `SplEffectSpec`, `SplPre`, and `ExitStepIff` -/

/-- Optional SPL Token effect descriptor for `ExitStepIff` (`none` = no SPL CPI). -/
structure SplEffectSpec (n : Nat) where
  flavor : TokenFlavor
  src    : Fin n
  dst    : Fin n
  auth   : Fin n
  amt    : Query.Inputs (Fin n) → UInt64 → UInt64
  pda    : Pubkey → Pubkey → Prop := fun _ _ => False

/-- Runtime-equivalent SPL transfer preconditions (`writable ∧ auth ∧ amt ≤ src ∧ no overflow`).
    When `eff = none`, trivially `True`. -/
def SplPre {n : Nat} (eff : Option (SplEffectSpec n))
    (x : Query.Inputs (Fin n)) (c : Chain) : Prop :=
  match eff with
  | none => True
  | some e =>
    let amt := e.amt x c.slot
    x.writable e.src = true ∧
    x.writable e.dst = true ∧
    (x.signer e.auth = true ∨ e.pda x.pid (x.key e.auth)) ∧
    amt ≤ (x.acct e.src).splAmount ∧
    (x.acct e.dst).splAmount.toNat + amt.toNat < 2 ^ 64

/-- Helper: extract evaluated transfer amount from `VerifiedCpiEffectHandler.eval`. -/
def effAmountOfEval {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiEffectHandler ι len α β) (spl : SplTransferCall ι α β)
    (x : Query.Inputs ι) (slot : UInt64) : UInt64 :=
  match h.eval x slot with
  | .ok (v, res, _, _) => spl.amount v res
  | .error _ => 0

/-- Canonical `SplEffectSpec n` derived from `VerifiedCpiEffectHandler` + `SplTransferCall`. -/
def SplEffectSpec.ofCall {n : Nat} {len : UInt64} {α β : Type}
    (flavor : TokenFlavor) (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (spl : SplTransferCall (Fin n) α β) (pda : Pubkey → Pubkey → Prop) : SplEffectSpec n where
  flavor := flavor
  src    := spl.src
  dst    := spl.dst
  auth   := spl.authAcct
  amt    := effAmountOfEval h spl
  pda    := pda

/-- Generic per-op exit/settlement iff specification (`percolator-lean#330` B1).
    Parameterized by:
    - `P : ProgramDispatch` (compiled entrypoint + `VerifyCpiHandler`),
    - `op : UInt8` (instruction opcode byte 0),
    - `roles : Fin n → DupRole` (per-op account-list duplicate policy),
    - `Pre : Query.Inputs (Fin n) → Scope → Chain → Prop` (static/chain preconditions, e.g. SPL setup,
      the `Scope` carries the trailing account metas),
    - `Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop` (local handler enabledness),
    - `eff : Option (SplEffectSpec n)` (`none` or SPL transfer preconditions),
    - `Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)`
      (exact committed accounts function).

    Captures:
    1. For every `PrefixWithDup n roles` tx satisfying `Pre`:
       `P.ok ↔ Enabled ∧ SplPre eff`, exact rollback on `¬ (Enabled ∧ SplPre eff)`,
       and exact committed accounts `(P.run ...).accts = Eff x s c` on success.
    2. For every tx satisfying `AgaveTxBounds` and `DupViolates roles ms`:
       `P.ok = false` and exact rollback `(P.run ...).accts = c.accts`.
    3. For every tx satisfying `AgaveTxBounds` with fewer than `n` accounts:
       `P.ok = false` and exact rollback `(P.run ...).accts = c.accts`. -/
def ExitStepIff {n : Nat} (P : ProgramDispatch) (op : UInt8) (roles : Fin n → DupRole)
    (Pre : Query.Inputs (Fin n) → Scope → Chain → Prop)
    (Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop)
    (eff : Option (SplEffectSpec n))
    (Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)) : Prop :=
  (∀ c pid ms sg ix (S : PrefixWithDup n roles c ms sg ix pid),
    0 < ix.size → byteArrayRead ix 0 = op →
    let idx := resolvedSlotIdx roles ms S.lenLe
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    Pre x s c →
    (P.ok c pid ms sg ix = true ↔ Enabled x s c ∧ SplPre eff x c) ∧
    (P.ok c pid ms sg ix = false ↔ ¬ (Enabled x s c ∧ SplPre eff x c)) ∧
    (¬ (Enabled x s c ∧ SplPre eff x c) → (P.run c pid ms sg ix).accts = c.accts) ∧
    (Enabled x s c ∧ SplPre eff x c → (P.run c pid ms sg ix).accts = Eff x s c)) ∧
  (∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = op →
    DupViolates roles ms →
    P.ok c pid ms sg ix = false ∧ (P.run c pid ms sg ix).accts = c.accts) ∧
  (∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = op →
    ms.length < n →
    P.ok c pid ms sg ix = false ∧ (P.run c pid ms sg ix).accts = c.accts)

/-- A successful run of an `ExitStepIff` instruction has passed both rejection arms, so its accounts
    satisfy `PrefixWithDup n roles`. -/
theorem ExitStepIff.prefix_of_ok {n : Nat} {P : ProgramDispatch} {op : UInt8} {roles : Fin n → DupRole}
    {Pre Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop} {eff : Option (SplEffectSpec n)}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (h : ExitStepIff P op roles Pre Enabled eff Eff) (hwf : DupRole.WellFormed roles)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hOk : P.ok c pid ms sg ix = true) : PrefixWithDup n roles c ms sg ix pid := by
  have hLen : n ≤ ms.length := Nat.le_of_not_lt fun short => by
    rw [(h.2.2 c pid ms sg ix hB hPos hOp short).1] at hOk
    cases hOk
  refine ⟨hB, hLen, (rolesAccept_or_dupViolates hwf hLen).resolve_right fun dup => ?_⟩
  rw [(h.2.1 c pid ms sg ix hB hPos hOp dup).1] at hOk
  cases hOk

/-- Standard `World.chainTrace_preserves` external-tx preservation predicate for `Inv : Chain → Prop`. -/
abbrev ExternalChainPreserves (pid : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) (Inv : Chain → Prop) : Prop :=
  ∀ c c', Inv c →
    (∀ k a, c.accts k = some a → a.owner = pid →
      ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' }) →
    (∀ k a', c.accts k = none → c'.accts k = some a' → a'.owner = pid →
      ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0) →
    (∀ k a, c.accts k = some a →
      a.isInitSplTokenV1 →
      ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
      (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
      (a.splCloseAuthOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splCloseAuth) →
      ∃ a', c'.accts k = some a' ∧
        a'.isInitSplTokenV1 ∧
        a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
        a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
        a'.splCloseAuthOpt = a.splCloseAuthOpt ∧ a'.splCloseAuth = a.splCloseAuth ∧
        a.splAmount.toNat ≤ a'.splAmount.toNat) →
    c.slot.toNat ≤ c'.slot.toNat →
    Inv c'

end Percolator.Audit
