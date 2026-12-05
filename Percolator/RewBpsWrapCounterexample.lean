/-
  Percolator.RewBpsWrapCounterexample — V2.2 port: the side condition `ChainDexMktRewBpsLe` of
  `ChainDexTrace.percolator_boundedTrace_preserves_dexConserved` is NECESSARY.

  Cause: `Program.creditTradeFee` computes `remFee := totalFee - rewFee` with WRAPPING `UInt64`
  subtraction. With `rewardBps = 2 * BPS_DEN` we get `rewFee = 2 * totalFee`, so
  `remFee = 2^64 - totalFee`; it is checked-added to `totalSurplus` (no overflow when
  `S < totalFee`) and `rewFee` to `totalRewards`. The Nat sum `C + I + R + S + F` then moves by
  `-f + (2^64 - f) + 2f = +2^64` while `V` stays the same.

  PART A (function level), `creditTradeFee_breaks_dexBuckets`: a concrete `SvmState` (dex data at
  `0x1000`, market data at `0x2000`) with `C = V = 100`, other buckets 0, `rewardBps = 20000`,
  `fundingCfg = 1`. `creditTradeFee … 10` returns `ok`, and afterwards `C + I + R + S + F = V + 2^64`.

  PART B (full chain level, over upstream's step relation), `rewBpsLe_necessary`: real mainnet
  `DeploymentFacts` keys; a start `Chain` `c₀` holding the dex (C = V = 1e9, I = R = S = F = 0), its
  SPL vault (amount 2e9), an active market with `rewardBps = 20000` and two empty portfolios (capital
  1e6 each). `c₀` satisfies `ChainDexConserved` and NOT `ChainDexMktRewBpsLe`. The step is a real
  `Trade` (op 11, mode 0, qty 1e6) run through `executeChainTxn … Program.dispatch` and packaged as
  one `PercolatorBoundedStep.inboundCpi` step, for EVERY `vaultBump` and every
  `tcb : PercolatorTCB …`, with `allowedSigners := True` and
  `allowedInboundPdas := (· ≠ df.vaultPdaKey)` (so the main theorem's `hInboundNeVault` holds).
  The dispatch returns `ok` (`trade_dispatch_ok`, the whole handler evaluated by the kernel), and in
  the committed `c₁` the dex reads `C = 1e9 - 2e4`, `I = R = 0`, `S = 2^64 - 2e4`, `F = 4e4`,
  `V = 1e9` (`postCheck_true`), so `ChainDexConserved df c₁` fails. `dexOnly_without_rewBps_false`
  states the consequence: for any TCB, the main theorem with `hRew₀` dropped is false.

  WHAT THIS DOES NOT SHOW:
  * `c₀` is not reachable from genesis by the program: Op 2 `CreateMarket` enforces
    `rewardBps ≤ BPS_DEN`, and `externalTx` steps cannot create non-zero program-owned data
    (`hNoFakeProg`). So this is not an exploit of the deployed program. It shows only that the
    theorem, stated for ARBITRARY start chains satisfying `ChainDexConserved`, needs the
    birth-immutability fact as a hypothesis (or a reachability argument in its place).
  * `PercolatorTCB` is a hypothesis, not built here (it contains a fixed-target SHA-256
    second-preimage assumption). Part B holds for every TCB; if no TCB existed for the mainnet keys,
    the main theorem and this counterexample would both be vacuous in the same way.
  * Only the `fundingCfg ≠ 0` (surplus) branch is exercised; the `fundingCfg = 0` (insurance)
    branch wraps the same way on paper but is not Lean-checked here.

  STRICTLY PURE KERNEL: `[propext, Classical.choice, Quot.sound]` only. No sorry, no axiom,
  no native_decide, no bv_decide, no maxHeartbeats. Concrete evaluation uses `decide +kernel`.
  Imported by nothing.
-/
import Percolator.ChainDexTrace

namespace Percolator.RewBpsWrapCounterexample

open LeanSVM Percolator Percolator.Program

/-! ## Part A: function-level witness on `Program.creditTradeFee` -/

/-- Dex account data pointer in the concrete witness state. -/
def dPtr : UInt64 := 0x1000
/-- Market account data pointer in the concrete witness state. -/
def mPtr : UInt64 := 0x2000
/-- Trade fee passed to `creditTradeFee`. -/
def fee : UInt64 := 10

/-- Concrete memory: dex `C = 100`, `I = R = S = F = 0`, `V = 100`; market `rewardBps = 20000`
    (`= 2 * BPS_DEN`), `fundingCfg = 1`, `insurance = rewardAccrued = 0`; every other byte `0`. -/
def mem0 (a : UInt64) : UInt8 :=
  if a == dPtr + DexOff.vaultBalance then 100
  else if a == dPtr + DexOff.totalCapital then 100
  else if a == mPtr + MktOff.rewardBps then 0x20
  else if a == mPtr + MktOff.rewardBps + 1 then 0x4E
  else if a == mPtr + MktOff.fundingCfg then 1
  else 0

def s0 : SvmState := { mem := mem0 }

def capOf (s : SvmState) : UInt64 := s.readU64 (dPtr + DexOff.totalCapital)
def insOf (s : SvmState) : UInt64 := s.readU64 (dPtr + DexOff.totalInsurance)
def resOf (s : SvmState) : UInt64 := s.readU64 (dPtr + DexOff.totalResidual)
def surOf (s : SvmState) : UInt64 := s.readU64 (dPtr + DexOff.totalSurplus)
def rewOf (s : SvmState) : UInt64 := s.readU64 (dPtr + DexOff.totalRewards)
def vaultOf (s : SvmState) : UInt64 := s.readU64 (dPtr + DexOff.vaultBalance)

/-- Nat five-bucket sum `C + I + R + S + F` of the dex data at `dPtr`. -/
def bucketSum (s : SvmState) : Nat :=
  (capOf s).toNat + (insOf s).toNat + (resOf s).toNat + (surOf s).toNat + (rewOf s).toNat

/-- The dex five-bucket equality `C + I + R + S + F = V` (the arithmetic conjunct of
    `ChainDexConserved`) read from `SvmState` memory at `dPtr`. -/
def DexBucketsEq (s : SvmState) : Prop := bucketSum s = (vaultOf s).toNat

instance (s : SvmState) : Decidable (DexBucketsEq s) := inferInstanceAs (Decidable (_ = _))

def mktRewardBps (s : SvmState) : UInt64 := s.readU64 (mPtr + MktOff.rewardBps)

/-- Boolean check on the step result. -/
def check : SvmStep Unit → Bool
  | .ok () s1 =>
      bucketSum s1 = bucketSum s0 + 2 ^ 64 && vaultOf s1 = vaultOf s0 &&
      capOf s1 = 90 && surOf s1 = 0 - 10 && rewOf s1 = 20
  | .err _ _ => false

theorem check_run : check (creditTradeFee dPtr mPtr fee s0) = true := by decide +kernel

theorem s0_facts :
    DexBucketsEq s0 ∧ BPS_DEN.toNat < (mktRewardBps s0).toNat ∧ mktRewardBps s0 = 2 * BPS_DEN := by
  decide +kernel

theorem creditTradeFee_breaks_dexBuckets :
    DexBucketsEq s0 ∧ BPS_DEN.toNat < (mktRewardBps s0).toNat ∧
    ∃ s1, creditTradeFee dPtr mPtr fee s0 = .ok () s1 ∧
      ¬ DexBucketsEq s1 ∧ bucketSum s1 = bucketSum s0 + 2 ^ 64 ∧ vaultOf s1 = vaultOf s0 := by
  refine ⟨s0_facts.1, s0_facts.2.1, ?_⟩
  have h := check_run
  generalize creditTradeFee dPtr mPtr fee s0 = r at h
  cases r with
  | err c s => simp [check] at h
  | ok u s1 =>
    cases u
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hs, hv⟩, _⟩, _⟩, _⟩ := h
    refine ⟨s1, rfl, ?_, hs, hv⟩
    have h0 := s0_facts.1
    unfold DexBucketsEq at *
    rw [hs, hv]; omega

/-! ## Part B: full chain-level counterexample over upstream `PercolatorBoundedTrace`

One real `Trade` (op 11, mode 0, qty = 1e6, no exec price) on a concrete `Chain` with the real mainnet
`DeploymentFacts` keys, taken as ONE upstream `PercolatorBoundedStep.inboundCpi` step. -/

section ChainWitness

open LeanSVM.Verify Percolator.Verify Percolator.Verify.ChainCommit Percolator.Verify.ChainBridge

/-- Little-endian byte `k` of a u64. -/
def leB (x : UInt64) (k : Nat) : UInt8 := (x >>> (8 * k).toUInt64).toUInt8

/-- Byte `j` (0..31) of a pubkey (4 little-endian u64 words). -/
def pkB (p : Pubkey) (j : Nat) : UInt8 :=
  if j < 8 then leB p.w0 j else if j < 16 then leB p.w1 (j - 8)
  else if j < 24 then leB p.w2 (j - 16) else leB p.w3 (j - 24)

/-- Account-data byte `i` from a field list: `(offset, width, value)` little-endian ints and
    `(offset, pubkey)` 32-byte keys; every other byte is `0`. -/
def fieldByte (us : List (Nat × Nat × UInt64)) (pks : List (Nat × Pubkey)) (i : Nat) : UInt8 :=
  match us.find? (fun (o, w, _) => o ≤ i && i < o + w) with
  | some (o, _, v) => leB v (i - o)
  | none => match pks.find? (fun (o, _) => o ≤ i && i < o + 32) with
    | some (o, p) => pkB p (i - o)
    | none => 0

def mkBA (n : Nat) (f : Nat → UInt8) : ByteArray := ByteArray.mk (Array.ofFn (n := n) fun i => f i.val)

abbrev df : DeploymentFacts := MainnetFacts.mainnetDeploymentFacts
abbrev PROG : Pubkey := MainnetFacts.MAINNET_PERCOLATOR_PROG
abbrev DEX : Pubkey := MainnetFacts.MAINNET_DEX
abbrev VAULT : Pubkey := MainnetFacts.MAINNET_VAULT_PDA
def MKT : Pubkey := ⟨101, 0, 0, 0⟩
def PFL_L : Pubkey := ⟨102, 0, 0, 0⟩
def OWN_L : Pubkey := ⟨103, 0, 0, 0⟩
def PFL_S : Pubkey := ⟨104, 0, 0, 0⟩
def OWN_S : Pubkey := ⟨105, 0, 0, 0⟩

def SLOT : UInt64 := 1000

/-- Dex: magic, vault PDA, `V = C = 1e9`, `I = R = S = F = 0`. -/
def dexBytes : ByteArray := mkBA 208 (fieldByte
  [(0, 4, MAGIC_DEX.toUInt64), (160, 8, 1000000000), (168, 8, 1000000000),
   (176, 8, 0), (184, 8, 0), (192, 8, 0), (200, 8, 0)]
  [(72, VAULT)])

/-- Active market `id = 1` on `DEX`: mark 1e6 (= $1), oracle fresh at `SLOT`, imBps 1000, mmBps 500,
    tradeFeeBps 100, maxMoveBps 1000, maxOi 1e9, ADL indices `ADL_ONE`, K at `K_ZERO`,
    `fundingCfg = 1`, premium EWMA at `PREM_ZERO`, and **`rewardBps = 20000 = 2 * BPS_DEN`**. -/
def mktBytes : ByteArray := mkBA 416 (fieldByte
  [(0, 4, MAGIC_MARKET.toUInt64), (8, 8, 1), (112, 8, 1000000), (120, 8, SLOT), (144, 8, 100),
   (160, 8, 1000), (168, 8, 500), (184, 8, 100), (192, 8, 1000), (208, 8, 1000000000),
   (272, 8, 0), (288, 8, ADL_ONE), (296, 8, ADL_ONE), (304, 8, K_ZERO), (312, 8, K_ZERO),
   (352, 8, 20000), (400, 8, 1), (408, 8, PREM_ZERO)]
  [(16, DEX)])

/-- Empty-leg portfolio on `DEX` owned by `owner` with capital 1e6. -/
def pflBytes (owner : Pubkey) (id : UInt64) : ByteArray := mkBA 976 (fieldByte
  [(0, 4, MAGIC_PORTFOLIO.toUInt64), (8, 8, id), (88, 8, 1000000)]
  [(24, DEX), (56, owner)])

/-- SPL Token v1 vault: SPL owner = vault PDA, amount 2e9, initialized, no delegate, not native. -/
def vaultBytes : ByteArray :=
  mkBA 165 (fun i => if i = 108 then 1 else fieldByte [(64, 8, 2000000000)] [(32, VAULT)] i)

def acct (k o : Pubkey) (d : ByteArray) : ChainAcct :=
  { key := k, owner := o, lamports := 1000000, data := d }

/-- Start chain. -/
def c₀ : Chain where
  accts := fun k =>
    if k = DEX then some (acct DEX PROG dexBytes)
    else if k = VAULT then some (acct VAULT splTokenProgId vaultBytes)
    else if k = MKT then some (acct MKT PROG mktBytes)
    else if k = PFL_L then some (acct PFL_L PROG (pflBytes OWN_L 1))
    else if k = PFL_S then some (acct PFL_S PROG (pflBytes OWN_S 2))
    else none
  slot := SLOT
  keysConsistent := by
    intro k a h
    by_cases h1 : k = DEX <;> simp only [h1, ↓reduceIte, Option.some.injEq] at h
    · subst h; subst h1; rfl
    by_cases h2 : k = VAULT <;> simp only [h2, ↓reduceIte, Option.some.injEq] at h
    · subst h; subst h2; rfl
    by_cases h3 : k = MKT <;> simp only [h3, ↓reduceIte, Option.some.injEq] at h
    · subst h; subst h3; rfl
    by_cases h4 : k = PFL_L <;> simp only [h4, ↓reduceIte, Option.some.injEq] at h
    · subst h; subst h4; rfl
    by_cases h5 : k = PFL_S <;> simp only [h5, ↓reduceIte, Option.some.injEq] at h
    · subst h; subst h5; rfl
    · cases h

/-- `Trade` account metas `[dex, mkt, pflL, ownerL, pflS, ownerS]`. -/
def metas : List TxAccMeta :=
  [⟨DEX, true⟩, ⟨MKT, true⟩, ⟨PFL_L, true⟩, ⟨OWN_L, false⟩, ⟨PFL_S, true⟩, ⟨OWN_S, false⟩]
def signers : List Pubkey := [OWN_L, OWN_S]
/-- `Trade` instruction: op 11, mode 0, qty 1e6 (10 bytes, so `execPrice = 0`). -/
def ix : ByteArray := mkBA 10 (fun i => if i = 0 then 11 else if i = 1 then 0 else leB 1000000 (i - 2))

/-- End chain: upstream's `executeChainTxn` of the `Trade` on `c₀`. -/
def c₁ : Chain := executeChainTxn c₀ df.percProgId Program.dispatch metas signers ix

/-- The `Trade` dispatch returns `ok` (kernel evaluation of the whole handler). -/
def tradeOk : Bool :=
  match Program.dispatch ACC_MEM_LO (serializeTx c₀ metas signers ix df.percProgId) with
  | .ok () _ => true
  | .err _ _ => false

theorem trade_dispatch_ok : tradeOk = true := by decide +kernel

/-- Post-state check: the dex account is present, still `percProgId`-owned and 208 bytes, and its
    buckets are `C = 1e9 - 2e4`, `I = R = 0`, `S = 2^64 - 2e4` (the wrapped `remFee`), `F = 4e4`,
    `V = 1e9`; so `C + I + R + S + F = V + 2^64`. -/
def postCheck : Bool :=
  match c₁.accts DEX with
  | some a =>
      a.owner == PROG && a.data.size == 208 &&
      (byteArrayReadU64 a.data 168).toNat == 999980000 &&
      (byteArrayReadU64 a.data 176).toNat == 0 &&
      (byteArrayReadU64 a.data 184).toNat == 0 &&
      (byteArrayReadU64 a.data 192).toNat == 2 ^ 64 - 20000 &&
      (byteArrayReadU64 a.data 200).toNat == 40000 &&
      (byteArrayReadU64 a.data 160).toNat == 1000000000
  | none => false

theorem postCheck_true : postCheck = true := by decide +kernel

theorem c₀_dexConserved : ChainDexConserved df c₀ := by
  refine ⟨acct DEX PROG dexBytes, acct VAULT splTokenProgId vaultBytes, rfl, ?_, ?_, rfl,
    ?_, ?_, ?_, ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [c₀, df, MainnetFacts.mainnetDeploymentFacts, ↓reduceIte]
  · have hne : VAULT ≠ DEX := by decide
    simp only [c₀, df, MainnetFacts.mainnetDeploymentFacts, hne, ↓reduceIte]
  all_goals decide +kernel

theorem c₀_not_rewBpsLe : ¬ ChainDexMktRewBpsLe df c₀ := by
  intro h
  have hA : c₀.accts MKT = some (acct MKT PROG mktBytes) := by
    have h1 : MKT ≠ DEX := by decide
    have h2 : MKT ≠ VAULT := by decide
    simp only [c₀, h1, h2, ↓reduceIte]
  have := h MKT _ hA rfl (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

theorem c₀_mkt_rewardBps :
    c₀.accts MKT = some (acct MKT PROG mktBytes) ∧
    (byteArrayReadU64 mktBytes MktOff.rewardBps.toNat).toNat = 2 * BPS_DEN.toNat := by
  refine ⟨?_, by decide +kernel⟩
  have h1 : MKT ≠ DEX := by decide
  have h2 : MKT ≠ VAULT := by decide
  simp only [c₀, h1, h2, ↓reduceIte]

theorem c₁_not_dexConserved : ¬ ChainDexConserved df c₁ := by
  rintro ⟨dexAcct, _, _, hDex, _, _, _, _, _, _, _, _, _, hSum, _⟩
  have hc := postCheck_true
  unfold postCheck at hc
  have hDex' : c₁.accts DEX = some dexAcct := hDex
  rw [hDex'] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hC⟩, hI⟩, hR⟩, hS⟩, hF⟩, hV⟩ := hc
  simp only [DexOff.totalCapital, DexOff.totalInsurance, DexOff.totalResidual, DexOff.totalSurplus,
    DexOff.totalRewards, DexOff.vaultBalance] at hSum
  rw [show (168 : UInt64).toNat = 168 from rfl, show (176 : UInt64).toNat = 176 from rfl,
    show (184 : UInt64).toNat = 184 from rfl, show (192 : UInt64).toNat = 192 from rfl,
    show (200 : UInt64).toNat = 200 from rfl, show (160 : UInt64).toNat = 160 from rfl] at hSum
  rw [hC, hI, hR, hS, hF, hV] at hSum
  omega

theorem trade_bounds_len : metas.length ≤ 255 := by decide

theorem trade_bounds_stride :
    ∀ m ∈ metas, (c₀.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  decide +kernel

theorem trade_bounds_total :
    ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c₀ metas signers) + 8 + ix.size + 32 < 2 ^ 64 := by
  decide +kernel

theorem trade_bounds : AgaveTxBounds c₀ metas signers ix :=
  ⟨trade_bounds_len, trade_bounds_stride, trade_bounds_total⟩

theorem trade_signers {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump) :
    ExtendedSignerOk tcb.isOffCurve (fun _ => True) (fun k => k ≠ df.vaultPdaKey) signers := by
  intro k hk
  have hne : k ≠ df.vaultPdaKey := by
    simp only [signers, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> decide
  by_cases hc : tcb.isOffCurve k
  · exact Or.inr ⟨hne, hc⟩
  · exact Or.inl ⟨trivial, hc⟩

/-- The `Trade` is ONE upstream `PercolatorBoundedStep.inboundCpi` step, for EVERY `vaultBump` / TCB,
    with `allowedSigners := True` and `allowedInboundPdas := (· ≠ df.vaultPdaKey)` (so the main
    theorem's `hInboundNeVault` holds). The signer side condition is discharged by a case split on
    the TCB's abstract `isOffCurve`, whichever way it decides `OWN_L` / `OWN_S`. -/
theorem trade_is_boundedTrace {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump) :
    PercolatorBoundedTrace df tcb (fun _ => True) (fun k => k ≠ df.vaultPdaKey) c₀ c₁ :=
  PercolatorBoundedTrace.step (PercolatorBoundedTrace.refl c₀)
    (PercolatorBoundedStep.inboundCpi metas signers ix (trade_signers tcb) trade_bounds)

/-- **MAIN COUNTEREXAMPLE.** There is a start chain satisfying `ChainDexConserved` (but not
    `ChainDexMktRewBpsLe`) and a one-step upstream `PercolatorBoundedTrace` — a successful real
    `Trade` — after which `ChainDexConserved` fails, for every TCB, with the main theorem's
    signer side condition `hInboundNeVault` satisfied. -/
theorem rewBpsLe_necessary :
    ∃ c₀ c₁ : Chain,
      ChainDexConserved df c₀ ∧ ¬ ChainDexMktRewBpsLe df c₀ ∧
      (∀ k : Pubkey, (fun k => k ≠ df.vaultPdaKey) k → k ≠ df.vaultPdaKey) ∧
      (∀ {vaultBump : UInt8} (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump),
        PercolatorBoundedTrace df tcb (fun _ => True) (fun k => k ≠ df.vaultPdaKey) c₀ c₁) ∧
      ¬ ChainDexConserved df c₁ :=
  ⟨c₀, c₁, c₀_dexConserved, c₀_not_rewBpsLe, fun _ h => h, fun tcb => trade_is_boundedTrace tcb,
    c₁_not_dexConserved⟩

/-- Consequence: given any TCB for the mainnet facts, the main theorem
    `ChainDexTrace.percolator_boundedTrace_preserves_dexConserved` with `hRew₀` DROPPED is false. -/
theorem dexOnly_without_rewBps_false {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump) :
    ¬ (∀ (allowedSigners allowedInboundPdas : Pubkey → Prop) (c₀ cₙ : Chain),
        (∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey) →
        ChainDexConserved df c₀ →
        PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
        ChainDexConserved df cₙ) := fun h =>
  c₁_not_dexConserved (h _ _ c₀ c₁ (fun _ h => h) c₀_dexConserved (trade_is_boundedTrace tcb))

/-- Sanity: the side condition really is what the main theorem consumes; with it, the main theorem
    applies to `c₀`-style starts, and `c₀` is excluded only by `ChainDexMktRewBpsLe`. -/
example {vaultBump : UInt8} (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (hRew : ChainDexMktRewBpsLe df c₀) : False :=
  c₁_not_dexConserved (ChainDexTrace.percolator_boundedTrace_preserves_dexConserved df tcb
    (fun _ h => h) c₀_dexConserved hRew (trade_is_boundedTrace tcb)).1

end ChainWitness

end Percolator.RewBpsWrapCounterexample
