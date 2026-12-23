-- 007IF (dripPay `if num == 0` forced not taken; defs copied from the mutant): THEOREM 16a plan_no_elapsed_no_drip is false on it.
def bpsShare (a bps : UInt64) : UInt64 := (a / 10000) * bps + ((a % 10000) * bps) / 10000
def dripShare (x num den : UInt64) : UInt64 := (x / den) * num + ((x % den) * num) / den
def lpBucket (a held lb : UInt64) : UInt64 := held + bpsShare a lb
def dripPay (x num den : UInt64) : UInt64 :=
  if false then 0 else if x ≤ den then x else dripShare x num den
def planLpPay (a held lb : UInt64) (toProto lpOk : Bool) (num den : UInt64) : UInt64 :=
  if toProto then 0 else if lpOk then dripPay (lpBucket a held lb) num den else 0
example : ¬ ∀ a held lb den : UInt64, planLpPay a held lb false true 0 den = 0 := by
  intro h; have := h 0 1 0 10; revert this; decide
