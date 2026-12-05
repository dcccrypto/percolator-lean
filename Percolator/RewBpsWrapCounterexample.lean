import Percolator.Program

namespace Percolator.RewBpsWrapCounterexample

open LeanSVM Percolator Percolator.Program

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

end Percolator.RewBpsWrapCounterexample
