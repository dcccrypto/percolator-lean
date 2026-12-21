import Companions.RiskController

/-! # RC v8b: the capital layer (lane lean-risk-v8b, owner decision PROD-016, council lean-risk-r10c #1/#2)

`ExitV8.solo_exit_v8` (RiskControllerExitV8.lean) is a theorem WITHOUT capital: over Toly's a653dcf rounding, cap and side
kernels it proves the RC route reaches flat, and every capital refusal (settle 107, buyer fee 108, buyer IM 107), oracle
freshness (106) and the RC's own gates are outside it. This file is the capital layer, kept separate. It works on the Nat
models of Core's margin kernels that `ExitV7b` already uses (`mReqN`, `dustN`, `imN`, `handReqN`):

* `window_handoff`, `window_path`: a same-side hand-off into an LP that met the stress lock, under the hypotheses in the
  signature of `window_path` (the signature is the formal statement). Which hypotheses the runtime ensures, what the user-facing
  "risk window" is, and where it is anchored: docs/risk-spec-2.11.md only.
* `lev_cap`: what the lock admits. LP notional·(σ·1e4 + (1e4 + σ)(im + fee)) ≤ 1e14·equity, i.e. ≤ 3.83× at
  σ 20%, im 5%, fee 0.1%.
* `pool_dominates`: no reallocation of RC capital between Core portfolios (LP ↔ receiver ↔ any other rcPda portfolio, by any
  keeper, under Core's withdraw rule) lands a hand-off that the pooled capital in one portfolio could not land
  (what that means outside the risk window: docs/risk-spec-2.11.md, "Outside the risk window").
* `split_topup_ok`: after the RC's on-chain Split top-up (`rxSplitNeed`), Core's buyer check on the receiver and the RC's
  post-Split `rxCovers` both hold.
* `stressImFee_sound`: the runtime stress kernel is ≥ its Nat model whenever it returns `.ok` (soundness direction). -/

namespace Companions.RiskController.CapitalV8
open ExitV7b

/-- The stressed mark `p + ⌈p·σ/1e4⌉` (`stressReq`). -/
def upN (p σ : Nat) : Nat := cdivN (p * σ) 10000
def pSigN (p σ : Nat) : Nat := p + upN p σ
/-- Core `adlDustMargin` (K:269) with `oi < raw`: its largest value, independent of the side's live `(oi, raw)`. -/
def dustMaxN (w : Nat) : Nat := if w = 0 then 0 else (w - 1) / 2000000 + 1
/-- Core `computeMarginWithAdlFloor` (K:282) with the worst-case dust margin. -/
def imMaxN (w p im minMm : Nat) : Nat := if w = 0 then 0 else max (mReqN w p im + dustMaxN w) minMm
/-- The loss of `w` effective units over the move `upN` (`⌈w·up/1e6⌉`). -/
def lossN (w p σ : Nat) : Nat := if w = 0 then 0 else cdivN (w * upN p σ) 1000000
/-- The v8b LP lock (runtime `stressReq`): IM (worst-case dust, minMm floor) + buyer fee at the stressed mark on `w` (= W) +
    the loss over the band on the loss leg `l` (= L* = max(wL + aL, wS + aS), `lpCovers`; `path_drain`, `tv_le_lstar`). -/
def stressReqN (w l p σ im minMm fee : Nat) : Nat :=
  if w = 0 then 0 else imMaxN w (pSigN p σ) im minMm + mReqN w (pSigN p σ) fee + lossN l p σ

/-! ## Monotonicity -/

theorem mReqN_mono_p (w : Nat) {p p' : Nat} (bps : Nat) (h : p ≤ p') : mReqN w p bps ≤ mReqN w p' bps := by
  unfold mReqN
  split
  · exact Nat.le_refl 0
  · exact cdivN_mono (Nat.mul_le_mul_right _ (cdivN_mono (Nat.mul_le_mul_left _ h)))

theorem dustN_le_max (w oi raw : Nat) : dustN w oi raw ≤ dustMaxN w := by
  unfold dustN dustMaxN
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, ite_false]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

theorem dustMaxN_mono {w w' : Nat} (h : w ≤ w') : dustMaxN w ≤ dustMaxN w' := by
  unfold dustMaxN
  by_cases hw : w = 0
  · simp [hw]
  · have hw' : w' ≠ 0 := by omega
    simp only [hw, hw', ite_false]
    exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

/-- Core's IM on any leg `post ≤ w`, at any mark `p ≤ p'` and any live `(oi, raw)`, is at most the lock's worst-case IM. -/
theorem imN_le_imMax (post w oi raw p p' im minMm : Nat) (hw : post ≤ w) (hp : p ≤ p') :
    imN post oi raw p im minMm ≤ imMaxN w p' im minMm := by
  unfold imN imMaxN
  by_cases h0 : post = 0
  · simp [h0]
  · have hw0 : w ≠ 0 := by omega
    simp only [h0, hw0, ite_false]
    have h1 : mReqN post p im ≤ mReqN w p' im :=
      Nat.le_trans (mReqN_mono p im hw) (mReqN_mono_p w im hp)
    have h2 : dustN post oi raw ≤ dustMaxN w := Nat.le_trans (dustN_le_max post oi raw) (dustMaxN_mono hw)
    omega

/-! ## The stress σ after the lock (lane v8f, council r13 #1: SetDials) -/

theorem upN_mono_sigma (p : Nat) {σ σ' : Nat} (h : σ ≤ σ') : upN p σ ≤ upN p σ' :=
  cdivN_mono (Nat.mul_le_mul_left _ h)

theorem pSigN_mono_sigma (p : Nat) {σ σ' : Nat} (h : σ ≤ σ') : pSigN p σ ≤ pSigN p σ' :=
  Nat.add_le_add_left (upN_mono_sigma p h) p

theorem imMaxN_mono_p (w im minMm : Nat) {p p' : Nat} (h : p ≤ p') : imMaxN w p im minMm ≤ imMaxN w p' im minMm := by
  unfold imMaxN
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, ite_false]
    have := mReqN_mono_p w im h
    omega

theorem lossN_mono_sigma (l p : Nat) {σ σ' : Nat} (h : σ ≤ σ') : lossN l p σ ≤ lossN l p σ' := by
  unfold lossN
  by_cases hl : l = 0
  · simp [hl]
  · simp only [hl, ite_false]
    exact cdivN_mono (Nat.mul_le_mul_left _ (upN_mono_sigma p h))

/-- The stress lock is monotone in σ: every term (the stressed mark, IM and fee there, the loss over the band) only grows. -/
theorem stressReqN_mono_sigma (w l p im minMm fee : Nat) {σ σ' : Nat} (h : σ ≤ σ') :
    stressReqN w l p σ im minMm fee ≤ stressReqN w l p σ' im minMm fee := by
  unfold stressReqN
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, ite_false]
    have hs := pSigN_mono_sigma p h
    exact Nat.add_le_add (Nat.add_le_add (imMaxN_mono_p w im minMm hs) (mReqN_mono_p w fee hs)) (lossN_mono_sigma l p h)

/-- **A lowered σ keeps the lock.** If the LP met the lock at σ with equity `E0`, it meets it at every σ' ≤ σ with the same W, L*,
    mark and equity. A RAISE has no such lemma (R9S at σ 2000 holds, at 3000 fails). What the runtime does with each:
    docs/risk-spec-2.11.md, "The anchor" and the σ row. -/
theorem lock_lowered (w l p0 σ σ' im minMm fee E0 : Nat) (hlock : stressReqN w l p0 σ im minMm fee ≤ E0) (h : σ' ≤ σ) :
    stressReqN w l p0 σ' im minMm fee ≤ E0 :=
  Nat.le_trans (stressReqN_mono_sigma w l p0 im minMm fee h) hlock

/-! ## The window -/

/-- **Hand-off lemma behind `window_path`.** Settled equity after the lock is `E1 ≥ E0 − drain − feesPrev`; `w` is the LP's
    worst exposure W (its leg plus the covered records on the side), `post ≤ w` the LP's leg after the hand-off of `q`. The
    conclusion is Core's buyer requirement on the LP (K:1102-1112). The statement is the signature. Status of the premises:
    docs/risk-spec-2.11.md. -/
theorem window_handoff (w l post q p0 p1 σ im minMm fee oi raw E0 E1 drain feesPrev : Nat)
    (hlock : stressReqN w l p0 σ im minMm fee ≤ E0)
    (hbook : E0 ≤ E1 + drain + feesPrev)
    (hdrain : drain ≤ lossN l p0 σ)
    (hfees : feesPrev + mReqN q p1 fee ≤ mReqN w (pSigN p0 σ) fee)
    (hp : p1 ≤ pSigN p0 σ) (hpost : post ≤ w) :
    handReqN post q oi raw p1 im minMm fee ≤ E1 := by
  unfold handReqN
  have hi := imN_le_imMax post w oi raw p1 (pSigN p0 σ) im minMm hpost hp
  by_cases hw : w = 0
  · have hp0 : post = 0 := by omega
    subst hp0
    have h0 : imN 0 oi raw p1 im minMm = 0 := by unfold imN; simp
    have hf0 : mReqN w (pSigN p0 σ) fee = 0 := by unfold mReqN; simp [hw]
    omega
  · unfold stressReqN at hlock
    simp only [hw, ite_false] at hlock
    omega

/-- Arithmetic: with `σ = 2000` the stressed mark is ≥ 1.2·p0, so every mark up to a 20% rise (and every fall) is ≤ it. -/
theorem pSig_covers_20pct (p0 p1 : Nat) (h : 10 * p1 ≤ 12 * p0) : p1 ≤ pSigN p0 2000 := by
  unfold pSigN upN cdivN
  omega

/-- One ceiling division, split in two, costs at most one unit more than the whole: `⌈x/d⌉ + ⌈y/d⌉ ≤ ⌈(x+y)/d⌉ + 1`. This is
    about ONE ceil level. Core's fee has two (notional, then bps), and no lemma here bounds the total excess of separately
    charged hand-off fees over one fee on their sum. -/
theorem cdivN_add_ge (x y d : Nat) (hd : 0 < d) : cdivN x d + cdivN y d ≤ cdivN (x + y) d + 1 := by
  unfold cdivN
  have h1 := Nat.div_add_mod (x + d - 1) d
  have h2 := Nat.div_add_mod (y + d - 1) d
  have h3 := Nat.div_add_mod (x + y + d - 1) d
  have h4 := Nat.mod_lt (x + d - 1) hd
  have h5 := Nat.mod_lt (y + d - 1) hd
  have h6 := Nat.mod_lt (x + y + d - 1) hd
  have key : d * ((x + d - 1) / d) + d * ((y + d - 1) / d) < d * ((x + y + d - 1) / d) + 2 * d := by omega
  have : (x + d - 1) / d + (y + d - 1) / d < (x + y + d - 1) / d + 2 := by
    have : d * ((x + d - 1) / d + (y + d - 1) / d) < d * ((x + y + d - 1) / d + 2) := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  omega

/-! ## What the lock admits -/

theorem cdivN_ge (x d : Nat) (hd : 0 < d) : x ≤ d * cdivN x d := le_mul_cdivN x d hd

/-- **Leverage the lock admits.** If the stress lock holds on `w` at mark `p0` within equity `E`, then
    `w·p0·(σ·1e4 + (1e4 + σ)·(im + fee)) ≤ 1e14·E`: the LP's notional `w·p0/1e6` is at most `1e8/(σ·1e4 + (1e4+σ)(im+fee))`
    times its equity. That is 3.83× at σ = 2000, im = 500, fee = 10 (today's pad 1000 rule: 6.62×). -/
theorem lossN_mono {w l : Nat} (p σ : Nat) (h : w ≤ l) : lossN w p σ ≤ lossN l p σ := by
  unfold lossN
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, show l ≠ 0 by omega, ite_false]
    exact cdivN_mono (Nat.mul_le_mul_right _ h)

theorem lev_cap (w l p0 σ im minMm fee E : Nat) (hw : 0 < w) (hl : w ≤ l) (h0 : stressReqN w l p0 σ im minMm fee ≤ E) :
    w * p0 * (σ * 10000 + (10000 + σ) * (im + fee)) ≤ 100000000000000 * E := by
  have h : imMaxN w (pSigN p0 σ) im minMm + mReqN w (pSigN p0 σ) fee + lossN w p0 σ ≤ E := by
    have := lossN_mono p0 σ hl
    unfold stressReqN at h0
    simp only [show w ≠ 0 by omega, ite_false] at h0
    omega
  unfold imMaxN at h
  simp only [show w ≠ 0 by omega, ite_false] at h
  -- lower bounds of each ceiling term by its exact value
  have hup : p0 * σ ≤ 10000 * upN p0 σ := cdivN_ge _ _ (by decide)
  have hps : 10000 * p0 + p0 * σ ≤ 10000 * pSigN p0 σ := by unfold pSigN; omega
  have hn : w * pSigN p0 σ ≤ 1000000 * cdivN (w * pSigN p0 σ) 1000000 := cdivN_ge _ _ (by decide)
  have him : cdivN (w * pSigN p0 σ) 1000000 * im ≤ 10000 * mReqN w (pSigN p0 σ) im := by
    unfold mReqN; simp only [show w ≠ 0 by omega, ite_false]; exact cdivN_ge _ _ (by decide)
  have hfe : cdivN (w * pSigN p0 σ) 1000000 * fee ≤ 10000 * mReqN w (pSigN p0 σ) fee := by
    unfold mReqN; simp only [show w ≠ 0 by omega, ite_false]; exact cdivN_ge _ _ (by decide)
  have hlo : w * upN p0 σ ≤ 1000000 * lossN w p0 σ := by
    unfold lossN; simp only [show w ≠ 0 by omega, ite_false]; exact cdivN_ge _ _ (by decide)
  have hmax : mReqN w (pSigN p0 σ) im ≤ max (mReqN w (pSigN p0 σ) im + dustMaxN w) minMm :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
  -- chain: w·p0·(1e4+σ)(im+fee) ≤ 1e4·w·pSig·(im+fee) ≤ 1e14·(mReq im + mReq fee); w·p0·σ·1e4 ≤ 1e8·w·up ≤ 1e14·loss
  have hA : w * p0 * ((10000 + σ) * (im + fee)) ≤ 100000000000000 * (mReqN w (pSigN p0 σ) im + mReqN w (pSigN p0 σ) fee) := by
    have e1 : w * p0 * ((10000 + σ) * (im + fee)) = w * (10000 * p0 + p0 * σ) * (im + fee) := by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have e2 : w * (10000 * p0 + p0 * σ) * (im + fee) ≤ w * (10000 * pSigN p0 σ) * (im + fee) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hps)
    have e3 : w * (10000 * pSigN p0 σ) * (im + fee) = 10000 * ((w * pSigN p0 σ) * (im + fee)) := by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm]
    have e4 : (w * pSigN p0 σ) * (im + fee) ≤ (1000000 * cdivN (w * pSigN p0 σ) 1000000) * (im + fee) :=
      Nat.mul_le_mul_right _ hn
    have e5 : (1000000 * cdivN (w * pSigN p0 σ) 1000000) * (im + fee) =
        1000000 * (cdivN (w * pSigN p0 σ) 1000000 * im + cdivN (w * pSigN p0 σ) 1000000 * fee) := by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm]
    omega
  have hB : w * p0 * (σ * 10000) ≤ 100000000000000 * lossN w p0 σ := by
    have e1 : w * p0 * (σ * 10000) = 10000 * (w * (p0 * σ)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have e2 : w * (p0 * σ) ≤ w * (10000 * upN p0 σ) := Nat.mul_le_mul_left _ hup
    have e3 : w * (10000 * upN p0 σ) = 10000 * (w * upN p0 σ) := by simp only [Nat.mul_left_comm]
    omega
  have hsum : lossN w p0 σ + (mReqN w (pSigN p0 σ) im + mReqN w (pSigN p0 σ) fee) ≤ E := by omega
  calc w * p0 * (σ * 10000 + (10000 + σ) * (im + fee))
      = w * p0 * (σ * 10000) + w * p0 * ((10000 + σ) * (im + fee)) := Nat.mul_add _ _ _
    _ ≤ 100000000000000 * lossN w p0 σ + 100000000000000 * (mReqN w (pSigN p0 σ) im + mReqN w (pSigN p0 σ) fee) :=
        Nat.add_le_add hB hA
    _ = 100000000000000 * (lossN w p0 σ + (mReqN w (pSigN p0 σ) im + mReqN w (pSigN p0 σ) fee)) := (Nat.mul_add _ _ _).symm
    _ ≤ 100000000000000 * E := Nat.mul_le_mul_left _ hsum

/-! ## Pooling dominates any split of RC capital -/

theorem cdivN_add_le' (x y d : Nat) (hd : 0 < d) : cdivN (x + y) d ≤ cdivN x d + cdivN y d := cdivN_add_le x y d hd

theorem mReqN_add_le (x y p bps : Nat) : mReqN (x + y) p bps ≤ mReqN x p bps + mReqN y p bps := by
  unfold mReqN
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp only [Nat.add_zero, ↓reduceIte]; exact Nat.le_refl _
  simp only [hx, hy, show x + y ≠ 0 by omega, ite_false]
  have h1 : cdivN ((x + y) * p) 1000000 ≤ cdivN (x * p) 1000000 + cdivN (y * p) 1000000 := by
    rw [Nat.add_mul]; exact cdivN_add_le _ _ _ (by decide)
  calc cdivN (cdivN ((x + y) * p) 1000000 * bps) 10000
      ≤ cdivN ((cdivN (x * p) 1000000 + cdivN (y * p) 1000000) * bps) 10000 :=
        cdivN_mono (Nat.mul_le_mul_right _ h1)
    _ = cdivN (cdivN (x * p) 1000000 * bps + cdivN (y * p) 1000000 * bps) 10000 := by rw [Nat.add_mul]
    _ ≤ _ := cdivN_add_le _ _ _ (by decide)

theorem dustN_add_le (x y oi raw : Nat) : dustN (x + y) oi raw ≤ dustN x oi raw + dustN y oi raw := by
  unfold dustN
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  by_cases hc : raw = 0 ∨ raw ≤ oi
  · have : raw = 0 ∨ raw ≤ oi ∨ x + y = 0 := by rcases hc with h | h <;> simp [h]
    simp only [this, ite_true]; exact Nat.zero_le _
  · have h1 : ¬ (raw = 0 ∨ raw ≤ oi ∨ x + y = 0) := by omega
    have h2 : ¬ (raw = 0 ∨ raw ≤ oi ∨ x = 0) := by omega
    have h3 : ¬ (raw = 0 ∨ raw ≤ oi ∨ y = 0) := by omega
    simp only [h1, h2, h3, ite_false]
    have a := Nat.div_add_mod (x + y - 1) 2000000
    have b := Nat.div_add_mod (x - 1) 2000000
    have c := Nat.div_add_mod (y - 1) 2000000
    have b' := Nat.mod_lt (x - 1) (show 0 < 2000000 by decide)
    have c' := Nat.mod_lt (y - 1) (show 0 < 2000000 by decide)
    have a' := Nat.mod_lt (x + y - 1) (show 0 < 2000000 by decide)
    omega

/-- Core IM is subadditive across portfolios (ceilings, the worst-case dust and the per-portfolio minMm floor only add). -/
theorem imN_add_le (x y oi raw p im minMm : Nat) :
    imN (x + y) oi raw p im minMm ≤ imN x oi raw p im minMm + imN y oi raw p im minMm := by
  unfold imN
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp [hx]
  simp only [hx, hy, show x + y ≠ 0 by omega, ite_false]
  have := mReqN_add_le x y p im
  have := dustN_add_le x y oi raw
  omega

/-- **Pooling dominates.** Portfolio A (the LP, leg `a`) moves `d` of its equity `Ea` to portfolio B (a receiver or any other
    rcPda portfolio, leg `b`, equity `Eb`) under Core's withdraw rule (A keeps `imN a`, VaultOps:94-96), and B then takes a
    hand-off of `q` effective units (Core's buyer check, K:1102-1112). Then the pooled capital `Ea + Eb` in ONE portfolio
    holding `a + b` would also take it. Contrapositive: if the pooled capital cannot take the hand-off (pooled equity < the pooled
    requirement), no keeper reallocation between RC portfolios lands it; only fresh capital does. -/
theorem pool_dominates (a b q oi raw p im minMm fee Ea Eb d : Nat)
    (hw : imN a oi raw p im minMm + d ≤ Ea)
    (hb : handReqN (b + q) q oi raw p im minMm fee ≤ Eb + d) :
    handReqN (a + b + q) q oi raw p im minMm fee ≤ Ea + Eb := by
  unfold handReqN at hb ⊢
  have := imN_add_le a (b + q) oi raw p im minMm
  rw [Nat.add_assoc]
  omega

/-! ## The Split top-up (council r10c #3) -/

/-- `bookReqN` is monotone in the leg (the RC's receiver gate). -/
theorem bookReqN_mono {w w' : Nat} (oi raw p im minMm fee pad : Nat) (h : w ≤ w') :
    bookReqN w oi raw p im minMm fee pad ≤ bookReqN w' oi raw p im minMm fee pad := by
  unfold bookReqN
  have := imN_mono oi raw p im minMm h
  have := mReqN_mono p fee h
  have := mReqN_mono p pad h
  omega

/-- After the RC's top-up the receiver's settled equity `E` is ≥ `rxSplitNeed`
    = `bookReqN (e + j + 1 + RX_ATOMS)` + fee(j). The hand-off of `j` grows its effective leg to `e' ≤ e + j + 1` (an ADL'd side
    rounds the intake up by ≤ 1, self-attack r1 A5). Then Core's buyer check on the receiver holds, and so does the RC's post-Split
    gate `rxCovers` (IM(e' + RX_ATOMS) + fee ≤ the equity left after the fee). The Split lands, whatever the receiver's state
    was: debt, an outsider's earlier Split, lpAuth's trim. -/
theorem split_topup_ok (e e' j oi raw p im minMm fee E : Nat) (he : e' ≤ e + j + 1)
    (hE : bookReqN (e + j + (4 + 1)) oi raw p im minMm fee 0 + mReqN j p fee ≤ E) :
    handReqN e' j oi raw p im minMm fee ≤ E ∧
    bookReqN (e' + 4) oi raw p im minMm fee 0 + mReqN j p fee ≤ E := by
  have h1 : bookReqN (e' + 4) oi raw p im minMm fee 0 ≤ bookReqN (e + j + (4 + 1)) oi raw p im minMm fee 0 :=
    bookReqN_mono oi raw p im minMm fee 0 (by omega)
  have h2 : imN e' oi raw p im minMm ≤ imN (e' + 4) oi raw p im minMm := imN_mono oi raw p im minMm (by omega)
  refine ⟨?_, by omega⟩
  unfold handReqN
  have h3 : imN (e' + 4) oi raw p im minMm ≤ bookReqN (e' + 4) oi raw p im minMm fee 0 := by
    unfold bookReqN; omega
  omega

/-! ## The drain over a path (self-attack r3 OSC and r4 FUND, ROOTCAUSE.md; owner decision PROD-018)

Between two gated actions three things move or drain the LP: the mark moves, Core charges funding, and ungated covered exits
move the LP's leg. Core settles the LP against its K index, and UpdateOracle moves K by the price step plus fundE6 in one
`applySidePay` (SO:211-249). So the drained quantity is K, not the mark. `k` is K in price units, with `k = p0` at the lock:
a mark step moves `k` by the same step, and a funding step `f` (paid to longs per unit, `f > 0` when shorts pay) moves `k` by
`f` and leaves the mark alone. Then `k − p0 = (mark − p0) + Σ funding` (`k_sub_p`): the price move plus the funding paid
since the lock. A bound `move × W` on the LP's loss assumes a fixed leg, and it broke (OSC: ±8% and a covered exit that
flipped the LP); a bound on the mark alone leaves out funding, and it broke (FUND). Summation by parts over K gives the right
bound: with every `k` of the path in `[p0 − up, p0 + up]`, the loss is ≤ `up·(|s| + U + D)`, where U / D are the leg's
total up / down moves. Exits consume records, so U ≤ aL and D ≤ aS, and `|s| + U + D ≤ L* = max(wL + aL, wS + aS)`.
The band is two-sided; why that matters: docs/risk-spec-2.11.md ("The risk window", hb). -/
namespace Path

/-- One event between two gated actions:
    * `px p`: the mark moves to `p`, and K moves by the same step;
    * `fund f`: Core charges funding `f` per unit through K (`f > 0`: shorts pay longs); the mark does not move;
    * `upd p f`: one Core UpdateOracle: the mark moves to `p` and K moves by the price step plus `f` in ONE step (Core nets
      the two into one `applySidePay`, SO:235-249), so only the K after the whole update must be in the band;
    * `leg s`: an ungated covered exit moves the LP leg to `s`. -/
inductive Ev where
  | px (p : Int)
  | fund (f : Int)
  | upd (p f : Int)
  | leg (s : Int)

/-- LP leg `s`, mark `p`, K index `k` (price units, `k = p0` at the lock), accumulated settle loss `loss` (atoms × 1e6),
    up-moves `U` and down-moves `D` of the leg. -/
structure PS where
  s : Int
  p : Int
  k : Int
  loss : Int
  U : Int
  D : Int

/-- Core's settle rule on a K step `k → k'`: the leg `s` loses `s·(k − k')`. -/
def step (st : PS) : Ev → PS
  | .px p' => { st with p := p', k := st.k + (p' - st.p), loss := st.loss + st.s * (st.p - p') }
  | .fund f => { st with k := st.k + f, loss := st.loss - st.s * f }
  | .upd p' f => { st with p := p', k := st.k + (p' - st.p) + f, loss := st.loss + st.s * (st.p - p') - st.s * f }
  | .leg s' => if st.s ≤ s' then { st with s := s', U := st.U + (s' - st.s) } else { st with s := s', D := st.D + (st.s - s') }

def run (st : PS) (es : List Ev) : PS := es.foldl step st

/-- The state at the LP's last gated action: leg `s0`, mark and K at `p0`, no loss, no leg moves. -/
def lock (s0 p0 : Int) : PS := { s := s0, p := p0, k := p0, loss := 0, U := 0, D := 0 }

/-- After every event of the path, K stays in the band `[p0 − up, p0 + up]`. -/
def inBand (p0 up : Int) : PS → List Ev → Prop
  | _, [] => True
  | st, e :: es => p0 - up ≤ (step st e).k ∧ (step st e).k ≤ p0 + up ∧ inBand p0 up (step st e) es

/-- The funding charged along a path, per unit (paid to longs). -/
def fundSum : List Ev → Int
  | [] => 0
  | .px _ :: es => fundSum es
  | .fund f :: es => f + fundSum es
  | .upd _ f :: es => f + fundSum es
  | .leg _ :: es => fundSum es

theorem step_leg_kp (st : PS) (s' : Int) : (step st (.leg s')).k = st.k ∧ (step st (.leg s')).p = st.p := by
  by_cases h : st.s ≤ s' <;> simp [step, h]

/-- **K is the mark plus the funding.** `k − p = (k₀ − p₀) + Σ funding`; from the lock, `k − p0 = (mark − p0) + Σ funding`. -/
theorem k_sub_p : ∀ (es : List Ev) (st : PS), (run st es).k - (run st es).p = st.k - st.p + fundSum es
  | [], st => by simp [run, fundSum]
  | .px p :: es, st => by
    have hr : run st (Ev.px p :: es) = run (step st (.px p)) es := rfl
    have hf : fundSum (Ev.px p :: es) = fundSum es := rfl
    rw [hr, k_sub_p es, hf]; simp only [step]; omega
  | .fund f :: es, st => by
    have hr : run st (Ev.fund f :: es) = run (step st (.fund f)) es := rfl
    have hf : fundSum (Ev.fund f :: es) = f + fundSum es := rfl
    rw [hr, k_sub_p es, hf]; simp only [step]; omega
  | .upd p f :: es, st => by
    have hr : run st (Ev.upd p f :: es) = run (step st (.upd p f)) es := rfl
    have hf : fundSum (Ev.upd p f :: es) = f + fundSum es := rfl
    rw [hr, k_sub_p es, hf]; simp only [step]; omega
  | .leg s :: es, st => by
    have hr : run st (Ev.leg s :: es) = run (step st (.leg s)) es := rfl
    have hf : fundSum (Ev.leg s :: es) = fundSum es := rfl
    have ⟨e1, e2⟩ := step_leg_kp st s
    rw [hr, k_sub_p es, hf, e1, e2]

theorem abs_mul_le (a b up : Int) (hb1 : -up ≤ b) (hb2 : b ≤ up) (ha : 0 ≤ a) : -(a * up) ≤ a * b ∧ a * b ≤ a * up := by
  constructor
  · have := Int.mul_le_mul_of_nonneg_left hb1 ha
    rw [Int.mul_neg] at this; exact this
  · exact Int.mul_le_mul_of_nonneg_left hb2 ha

/-- Invariant: `loss + s·(k − p0) = X` with `|X| ≤ up·(U + D)`, `s = s0 + U − D`, `U, D ≥ 0`, K in band. -/
theorem inv_run (p0 up s0 : Int) (hup : 0 ≤ up) : ∀ (es : List Ev) (st : PS),
    inBand p0 up st es → p0 - up ≤ st.k → st.k ≤ p0 + up → 0 ≤ st.U → 0 ≤ st.D → st.s = s0 + st.U - st.D →
    -(up * (st.U + st.D)) ≤ st.loss + st.s * (st.k - p0) → st.loss + st.s * (st.k - p0) ≤ up * (st.U + st.D) →
    let r := run st es
    p0 - up ≤ r.k ∧ r.k ≤ p0 + up ∧ 0 ≤ r.U ∧ 0 ≤ r.D ∧ r.s = s0 + r.U - r.D ∧
    -(up * (r.U + r.D)) ≤ r.loss + r.s * (r.k - p0) ∧ r.loss + r.s * (r.k - p0) ≤ up * (r.U + r.D)
  | [], st, _, h1, h2, h3, h4, h5, h6, h7 => ⟨h1, h2, h3, h4, h5, h6, h7⟩
  | .px p :: es, st, hb, _, _, h3, h4, h5, h6, h7 => by
    obtain ⟨b1, b2, hb⟩ := hb
    have e : (st.loss + st.s * (st.p - p)) + st.s * (st.k + (p - st.p) - p0) = st.loss + st.s * (st.k - p0) := by
      rw [Int.add_assoc, ← Int.mul_add]; congr 2; omega
    have hr : run st (Ev.px p :: es) = run (step st (.px p)) es := rfl
    simp only []; rw [hr]
    exact inv_run p0 up s0 hup es (step st (.px p)) hb b1 b2 h3 h4 h5
      (by simp only [step]; rw [e]; exact h6) (by simp only [step]; rw [e]; exact h7)
  | .fund f :: es, st, hb, _, _, h3, h4, h5, h6, h7 => by
    obtain ⟨b1, b2, hb⟩ := hb
    have m : st.s * (st.k + f - p0) = st.s * (st.k - p0) + st.s * f := by
      rw [← Int.mul_add]; congr 1; omega
    have e : (st.loss - st.s * f) + st.s * (st.k + f - p0) = st.loss + st.s * (st.k - p0) := by
      rw [m]; omega
    have hr : run st (Ev.fund f :: es) = run (step st (.fund f)) es := rfl
    simp only []; rw [hr]
    exact inv_run p0 up s0 hup es (step st (.fund f)) hb b1 b2 h3 h4 h5
      (by simp only [step]; rw [e]; exact h6) (by simp only [step]; rw [e]; exact h7)
  | .upd p f :: es, st, hb, _, _, h3, h4, h5, h6, h7 => by
    obtain ⟨b1, b2, hb⟩ := hb
    have m : st.s * (st.k + (p - st.p) + f - p0) = st.s * (st.k - p0) + st.s * (p - st.p) + st.s * f := by
      rw [← Int.mul_add, ← Int.mul_add]; congr 1; omega
    have m2 : st.s * (st.p - p) = -(st.s * (p - st.p)) := by
      rw [← Int.mul_neg]; congr 1; omega
    have e : (st.loss + st.s * (st.p - p) - st.s * f) + st.s * (st.k + (p - st.p) + f - p0) = st.loss + st.s * (st.k - p0) := by
      rw [m, m2]; omega
    have hr : run st (Ev.upd p f :: es) = run (step st (.upd p f)) es := rfl
    simp only []; rw [hr]
    exact inv_run p0 up s0 hup es (step st (.upd p f)) hb b1 b2 h3 h4 h5
      (by simp only [step]; rw [e]; exact h6) (by simp only [step]; rw [e]; exact h7)
  | .leg s' :: es, st, hb, h1, h2, h3, h4, h5, h6, h7 => by
    have hd1 : -up ≤ st.k - p0 := by omega
    have hd2 : st.k - p0 ≤ up := by omega
    have key : st.loss + s' * (st.k - p0) = (st.loss + st.s * (st.k - p0)) + (s' - st.s) * (st.k - p0) := by
      rw [Int.add_assoc, ← Int.add_mul]; congr 2; omega
    have hr : run st (Ev.leg s' :: es) = run (step st (.leg s')) es := rfl
    have hb' : inBand p0 up (step st (.leg s')) es := hb.2.2
    by_cases hs : st.s ≤ s'
    · have hst : step st (.leg s') = { st with s := s', U := st.U + (s' - st.s) } := by simp [step, hs]
      simp only [] ; rw [hr, hst]; rw [hst] at hb'
      have ⟨m1, m2⟩ := abs_mul_le (s' - st.s) (st.k - p0) up hd1 hd2 (by omega)
      have u1 : up * (st.U + (s' - st.s) + st.D) = up * (st.U + st.D) + (s' - st.s) * up := by
        rw [Int.mul_comm (s' - st.s) up, ← Int.mul_add]; congr 1; omega
      exact inv_run p0 up s0 hup es { st with s := s', U := st.U + (s' - st.s) } hb' h1 h2 (by simp only []; omega) h4
        (by simp only []; omega) (by simp only []; rw [key, u1]; omega) (by simp only []; rw [key, u1]; omega)
    · have hst : step st (.leg s') = { st with s := s', D := st.D + (st.s - s') } := by simp [step, hs]
      simp only [] ; rw [hr, hst]; rw [hst] at hb'
      have ⟨m1, m2⟩ := abs_mul_le (st.s - s') (st.k - p0) up hd1 hd2 (by omega)
      have neg : (s' - st.s) * (st.k - p0) = -((st.s - s') * (st.k - p0)) := by
        rw [← Int.neg_mul]; congr 1; omega
      have u1 : up * (st.U + (st.D + (st.s - s'))) = up * (st.U + st.D) + (st.s - s') * up := by
        rw [Int.mul_comm (st.s - s') up, ← Int.mul_add]; congr 1; omega
      exact inv_run p0 up s0 hup es { st with s := s', D := st.D + (st.s - s') } hb' h1 h2 h3 (by simp only []; omega)
        (by simp only []; omega) (by simp only []; rw [key, neg, u1]; omega) (by simp only []; rw [key, neg, u1]; omega)

/-- **Path drain over K (price + funding).** From the lock state (mark and K at p0, leg s0, no loss, no moves), on any path of
    mark steps, funding steps and leg steps whose K values stay in the band, the accumulated settle loss (atoms × 1e6) is
    ≤ `up·(U + D + |s|)` at every point of the path. -/
theorem path_drain (p0 up s0 : Int) (hup : 0 ≤ up) (es : List Ev) (hb : inBand p0 up (lock s0 p0) es) :
    let r := run (lock s0 p0) es
    r.loss ≤ up * (r.U + r.D + (r.s.natAbs : Int)) ∧ r.s = s0 + r.U - r.D ∧ 0 ≤ r.U ∧ 0 ≤ r.D := by
  have h := inv_run p0 up s0 hup es (lock s0 p0) hb (by simp [lock]; omega) (by simp [lock]; omega)
    (by simp [lock]) (by simp [lock]) (by simp [lock]) (by simp [lock]) (by simp [lock])
  simp only [] at h ⊢
  obtain ⟨b1, b2, hU, hD, hs, _, h7⟩ := h
  refine ⟨?_, hs, hU, hD⟩
  generalize run (lock s0 p0) es = r at *
  have hd1 : -up ≤ r.k - p0 := by omega
  have hd2 : r.k - p0 ≤ up := by omega
  rcases Int.natAbs_eq r.s with e | e
  · have hs0 : 0 ≤ r.s := by omega
    have ⟨m1, _⟩ := abs_mul_le r.s (r.k - p0) up hd1 hd2 hs0
    have : up * (r.U + r.D + (r.s.natAbs : Int)) = up * (r.U + r.D) + r.s * up := by
      rw [← e, Int.mul_comm r.s up, ← Int.mul_add]
    rw [this]; omega
  · have hs0 : 0 ≤ -r.s := by omega
    have ⟨_, m2⟩ := abs_mul_le (-r.s) (r.k - p0) up hd1 hd2 hs0
    have : up * (r.U + r.D + (r.s.natAbs : Int)) = up * (r.U + r.D) + (-r.s) * up := by
      rw [← Int.neg_eq_of_add_eq_zero (by omega : r.s + (r.s.natAbs : Int) = 0), Int.mul_comm (-r.s) up, ← Int.mul_add]
    rw [this]
    have : r.s * (r.k - p0) = -((-r.s) * (r.k - p0)) := by rw [Int.neg_mul, Int.neg_neg]
    omega

/-- **The loss leg.** Exits move the LP leg up by U ≤ aL (long records and the long receiver) and down by D ≤ aS. With
    `wL ≥ s0 + aL` and `wS ≥ aS − s0` (the RC's W sides), `|s| + U + D ≤ L* = max(wL + aL, wS + aS)`. -/
theorem tv_le_lstar (s0 U D aL aS wL wS : Int) (_hU : 0 ≤ U) (_hD : 0 ≤ D) (hUa : U ≤ aL) (hDa : D ≤ aS)
    (hwL : s0 + aL ≤ wL) (hwS : aS - s0 ≤ wS) :
    ((s0 + U - D).natAbs : Int) + U + D ≤ max (wL + aL) (wS + aS) := by
  rcases Int.natAbs_eq (s0 + U - D) with e | e
  · rw [← e]; omega
  · have : ((s0 + U - D).natAbs : Int) = -(s0 + U - D) := by omega
    rw [this]; omega

end Path

/-- Arithmetic (σ = 20%): if the K move since the lock, `x = (mark − p0) + Σ funding paid to longs` (`Path.k_sub_p`), is within
    20% of the lock mark in EITHER direction (`−p0 ≤ 5x ≤ p0`), then K is inside the band `p0 ± ⌈p0·σ/1e4⌉`. -/
theorem band_20pct (p0 : Nat) (x : Int) (h1 : -(p0 : Int) ≤ 5 * x) (h2 : 5 * x ≤ (p0 : Int)) :
    (p0 : Int) - (upN p0 2000 : Int) ≤ p0 + x ∧ (p0 : Int) + x ≤ p0 + (upN p0 2000 : Int) := by
  unfold upN cdivN
  omega

/-- **`window_path`: the formal statement of the risk window.** The signature is the statement: each hypothesis is a binder,
    and the conclusion is Core's buyer requirement on the LP for a same-side hand-off of `q` at mark `p1`. Which binders the
    runtime ensures and which are path facts, what each costs, the one premise with no binder (no liquidation / ADL), the
    anchor (`p0`, `E0`, `s0`) and the rows that measure it: docs/risk-spec-2.11.md ("The risk window", "The anchor") and
    nowhere else. -/
theorem window_path (w l post q p0 p1 σ im minMm fee oi raw E0 E1 feesPrev : Nat) (s0 aL aS wL wS : Int) (es : List Path.Ev)
    (hlock : stressReqN w l p0 σ im minMm fee ≤ E0)
    (hb : Path.inBand p0 (upN p0 σ) (Path.lock s0 p0) es)
    (hUa : (Path.run (Path.lock s0 p0) es).U ≤ aL)
    (hDa : (Path.run (Path.lock s0 p0) es).D ≤ aS)
    (hwL : s0 + aL ≤ wL) (hwS : aS - s0 ≤ wS) (hl : max (wL + aL) (wS + aS) ≤ l)
    (hbook : 1000000 * (E0 : Int) ≤ 1000000 * (E1 + feesPrev) + (Path.run (Path.lock s0 p0) es).loss)
    (hfees : feesPrev + mReqN q p1 fee ≤ mReqN w (pSigN p0 σ) fee)
    (hp : p1 ≤ pSigN p0 σ) (hpost : post ≤ w) :
    handReqN post q oi raw p1 im minMm fee ≤ E1 := by
  have hd := Path.path_drain p0 (upN p0 σ) s0 (by omega) es hb
  simp only [] at hd
  obtain ⟨hloss, hs, hU, hD⟩ := hd
  generalize hr : Path.run (Path.lock s0 p0) es = r at *
  have ht := Path.tv_le_lstar s0 r.U r.D aL aS wL wS hU hD hUa hDa hwL hwS
  rw [← hs] at ht
  -- the exact loss ≤ up·l ≤ 1e6·lossN l
  have hl0 : r.loss ≤ (upN p0 σ : Int) * l := by
    have : (upN p0 σ : Int) * (r.U + r.D + (r.s.natAbs : Int)) ≤ (upN p0 σ : Int) * l :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hcd : l * upN p0 σ ≤ 1000000 * lossN l p0 σ := by
    unfold lossN
    by_cases h0 : l = 0
    · simp [h0]
    · simp only [h0, ite_false]; exact le_mul_cdivN _ _ (by decide)
  have hA : ((l * upN p0 σ : Nat) : Int) = (l : Int) * (upN p0 σ : Int) := Int.natCast_mul _ _
  have hcd' : ((l * upN p0 σ : Nat) : Int) ≤ 1000000 * (lossN l p0 σ : Int) := by omega
  have hdrain : E0 ≤ E1 + lossN l p0 σ + feesPrev := by
    have : (upN p0 σ : Int) * l = (l : Int) * (upN p0 σ : Int) := Int.mul_comm _ _
    have h6 : 1000000 * (E0 : Int) ≤ 1000000 * ((E1 + lossN l p0 σ + feesPrev : Nat) : Int) := by omega
    have := Int.le_of_mul_le_mul_left h6 (by decide)
    exact Int.ofNat_le.mp this
  exact window_handoff w l post q p0 p1 σ im minMm fee oi raw E0 E1 (lossN l p0 σ) feesPrev hlock hdrain (Nat.le_refl _) hfees hp hpost

/-- **The FUND edge, kernel-checked (non-vacuity of `window_path` with funding).** R9S book on the test market (mark 100 USDC
    = 1e8 atoms, im 5%, fee 0.1%, minMm 1 USDC, σ 20%): LP short 296 with short records 4 (s0 = −296e6, aS = 4e6, aL = 0,
    wS = 300e6, wL = 0, so W = 300e6 and L* = 304e6), at its lock 7,916.000150 USDC. The mark rises 10% and the LP pays 10%
    funding (K at +20%: the combined edge). The LP's settled equity is the lock minus Core's settle loss 296 × 20 = 5,920 USDC,
    and alice's hand-off (LP leg 298 at mark 110, her 2 units) is covered by it: this instantiates each binder of `window_path`. -/
theorem fund_edge_instance :
    handReqN 298000000 2000000 0 0 110000000 500 1000000 10 ≤ 1996000150 :=
  window_path 300000000 304000000 298000000 2000000 100000000 110000000 2000 500 1000000 10 0 0 7916000150 1996000150 0
    (-296000000) 0 4000000 0 300000000 [.px 110000000, .fund 10000000]
    (by decide) (by simp only [Path.inBand]; decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- **One netted UpdateOracle (non-vacuity of `upd`).** The same book after funding alone has taken K to +20% (mark still 100);
    then one update moves the mark +5% with 5% funding the other way (longs pay). Core nets the two (K stays at +20%); a
    `px`-then-`fund` model would pass through +25% and leave the band, the `upd` event does not. The hand-off at mark 105 lands. -/
theorem upd_net_instance :
    handReqN 298000000 2000000 0 0 105000000 500 1000000 10 ≤ 1996000150 :=
  window_path 300000000 304000000 298000000 2000000 100000000 105000000 2000 500 1000000 10 0 0 7916000150 1996000150 0
    (-296000000) 0 4000000 0 300000000 [.fund 20000000, .upd 105000000 (-5000000)]
    (by decide) (by simp only [Path.inBand]; decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-! ## Numbers (kernel-evaluated): the test market (mark 100 USDC = 1e8 atoms, im 500, fee 10, minMm 1 USDC) -/

/-- At σ = 2000 the lock on W = 1000 units (1e9 effective atoms; notional 100,000 USDC) is 26,120.0005 USDC (26120000500 atoms), i.e. 26.12%
    of notional (3.83×), and the stressed mark is 120 USDC. -/
theorem lock_numbers :
    pSigN 100000000 2000 = 120000000 ∧ stressReqN 1000000000 1000000000 100000000 2000 500 1000000 10 = 26120000500 := by
  constructor <;> decide

/-! ## v8e: the anchor mark p0 (replaces the v8d PROD-030 scalar budget)

The runtime (`RiskController.anchorP0`, `lpHeadP`, `eqAt`; spec docs/risk-spec-2.11.md "The anchor") stores the mark p0 of the fill
that opened the holder records. While records are open, an LpWithdraw from the LP must leave the lock holding live AND at p0: the
requirement at p0 (`stressReqN W L* p0 σ`) on the CURRENT W and L*, within the LP's settled equity re-marked to p0 (`eqAt`: the current
leg `s` moved from the live mark `p` to p0, price only). This section proves what that buys:
* `Path.window_path_legs`: `window_path` needs the K band only where the LP leg moves (an exit) and at the hand-off; mark and funding
  steps in between may leave it.
* `Anchor.window_rewind`: a check that held at p0 with the re-marked equity covers every hand-off whose K (measured as the mark plus
  the funding since the check) is back inside the band around p0, however far the mark was at the check.
* `Anchor.walk_bound`: over ANY sequence of LP withdrawals and mark moves (the r6 walk) the LP takes at most the headroom at p0 it had
  at the start; `Anchor.at0_px`: a mark move does not change the equity at p0.
* `Anchor.req_mono`, `Anchor.exit_long_noninc` / `exit_short_noninc`, `Anchor.req_after_exit`: the requirement at p0 falls as holders
  close (liveness: the r8 XGR lock is gone).
Not modelled: the runtime's rounding of the re-mark (`eqAt` rounds against the LP: `⌈m·d/1e6⌉` for a loss, `⌊(m − 1)·d/1e6⌋` for a
gain; ASSUMED to dominate the exact `s·(p0 − p)` used here, with `m` Core's ceiling of the effective leg), Core's K rounding dust, and
the handler-to-model refinement (code reading plus the rc-ratchet rows). -/

namespace Path

/-- The K band is required only where the LP leg moves (a covered exit, `leg`); mark, funding and oracle steps are free. -/
def legBand (p0 up : Int) : PS → List Ev → Prop
  | _, [] => True
  | st, .px p :: es => legBand p0 up (step st (.px p)) es
  | st, .fund f :: es => legBand p0 up (step st (.fund f)) es
  | st, .upd p f :: es => legBand p0 up (step st (.upd p f)) es
  | st, .leg s' :: es => p0 - up ≤ st.k ∧ st.k ≤ p0 + up ∧ legBand p0 up (step st (.leg s')) es

/-- `inv_run` with the band only at leg steps: `loss + s·(k − p0) = X`, `|X| ≤ up·(U + D)`. -/
theorem inv_run_legs (p0 up s0 : Int) (hup : 0 ≤ up) : ∀ (es : List Ev) (st : PS),
    legBand p0 up st es → 0 ≤ st.U → 0 ≤ st.D → st.s = s0 + st.U - st.D →
    -(up * (st.U + st.D)) ≤ st.loss + st.s * (st.k - p0) → st.loss + st.s * (st.k - p0) ≤ up * (st.U + st.D) →
    let r := run st es
    0 ≤ r.U ∧ 0 ≤ r.D ∧ r.s = s0 + r.U - r.D ∧
    -(up * (r.U + r.D)) ≤ r.loss + r.s * (r.k - p0) ∧ r.loss + r.s * (r.k - p0) ≤ up * (r.U + r.D)
  | [], st, _, h3, h4, h5, h6, h7 => ⟨h3, h4, h5, h6, h7⟩
  | .px p :: es, st, hb, h3, h4, h5, h6, h7 => by
    have e : (st.loss + st.s * (st.p - p)) + st.s * (st.k + (p - st.p) - p0) = st.loss + st.s * (st.k - p0) := by
      rw [Int.add_assoc, ← Int.mul_add]; congr 2; omega
    have hr : run st (Ev.px p :: es) = run (step st (.px p)) es := rfl
    simp only []; rw [hr]
    exact inv_run_legs p0 up s0 hup es (step st (.px p)) hb h3 h4 h5
      (by simp only [step]; rw [e]; exact h6) (by simp only [step]; rw [e]; exact h7)
  | .fund f :: es, st, hb, h3, h4, h5, h6, h7 => by
    have m : st.s * (st.k + f - p0) = st.s * (st.k - p0) + st.s * f := by
      rw [← Int.mul_add]; congr 1; omega
    have e : (st.loss - st.s * f) + st.s * (st.k + f - p0) = st.loss + st.s * (st.k - p0) := by
      rw [m]; omega
    have hr : run st (Ev.fund f :: es) = run (step st (.fund f)) es := rfl
    simp only []; rw [hr]
    exact inv_run_legs p0 up s0 hup es (step st (.fund f)) hb h3 h4 h5
      (by simp only [step]; rw [e]; exact h6) (by simp only [step]; rw [e]; exact h7)
  | .upd p f :: es, st, hb, h3, h4, h5, h6, h7 => by
    have m : st.s * (st.k + (p - st.p) + f - p0) = st.s * (st.k - p0) + st.s * (p - st.p) + st.s * f := by
      rw [← Int.mul_add, ← Int.mul_add]; congr 1; omega
    have m2 : st.s * (st.p - p) = -(st.s * (p - st.p)) := by
      rw [← Int.mul_neg]; congr 1; omega
    have e : (st.loss + st.s * (st.p - p) - st.s * f) + st.s * (st.k + (p - st.p) + f - p0) = st.loss + st.s * (st.k - p0) := by
      rw [m, m2]; omega
    have hr : run st (Ev.upd p f :: es) = run (step st (.upd p f)) es := rfl
    simp only []; rw [hr]
    exact inv_run_legs p0 up s0 hup es (step st (.upd p f)) hb h3 h4 h5
      (by simp only [step]; rw [e]; exact h6) (by simp only [step]; rw [e]; exact h7)
  | .leg s' :: es, st, hb, h3, h4, h5, h6, h7 => by
    obtain ⟨h1, h2, hb'⟩ := hb
    have hd1 : -up ≤ st.k - p0 := by omega
    have hd2 : st.k - p0 ≤ up := by omega
    have key : st.loss + s' * (st.k - p0) = (st.loss + st.s * (st.k - p0)) + (s' - st.s) * (st.k - p0) := by
      rw [Int.add_assoc, ← Int.add_mul]; congr 2; omega
    have hr : run st (Ev.leg s' :: es) = run (step st (.leg s')) es := rfl
    by_cases hs : st.s ≤ s'
    · have hst : step st (.leg s') = { st with s := s', U := st.U + (s' - st.s) } := by simp [step, hs]
      simp only [] ; rw [hr, hst]; rw [hst] at hb'
      have ⟨m1, m2⟩ := abs_mul_le (s' - st.s) (st.k - p0) up hd1 hd2 (by omega)
      have u1 : up * (st.U + (s' - st.s) + st.D) = up * (st.U + st.D) + (s' - st.s) * up := by
        rw [Int.mul_comm (s' - st.s) up, ← Int.mul_add]; congr 1; omega
      exact inv_run_legs p0 up s0 hup es { st with s := s', U := st.U + (s' - st.s) } hb' (by simp only []; omega) h4
        (by simp only []; omega) (by simp only []; rw [key, u1]; omega) (by simp only []; rw [key, u1]; omega)
    · have hst : step st (.leg s') = { st with s := s', D := st.D + (st.s - s') } := by simp [step, hs]
      simp only [] ; rw [hr, hst]; rw [hst] at hb'
      have ⟨m1, m2⟩ := abs_mul_le (st.s - s') (st.k - p0) up hd1 hd2 (by omega)
      have neg : (s' - st.s) * (st.k - p0) = -((st.s - s') * (st.k - p0)) := by
        rw [← Int.neg_mul]; congr 1; omega
      have u1 : up * (st.U + (st.D + (st.s - s'))) = up * (st.U + st.D) + (st.s - s') * up := by
        rw [Int.mul_comm (st.s - s') up, ← Int.mul_add]; congr 1; omega
      exact inv_run_legs p0 up s0 hup es { st with s := s', D := st.D + (st.s - s') } hb' h3 (by simp only []; omega)
        (by simp only []; omega) (by simp only []; rw [key, neg, u1]; omega) (by simp only []; rw [key, neg, u1]; omega)

/-- `path_drain` with the band only at leg steps and at the end. -/
theorem path_drain_legs (p0 up s0 : Int) (hup : 0 ≤ up) (es : List Ev) (hb : legBand p0 up (lock s0 p0) es)
    (hk1 : p0 - up ≤ (run (lock s0 p0) es).k) (hk2 : (run (lock s0 p0) es).k ≤ p0 + up) :
    let r := run (lock s0 p0) es
    r.loss ≤ up * (r.U + r.D + (r.s.natAbs : Int)) ∧ r.s = s0 + r.U - r.D ∧ 0 ≤ r.U ∧ 0 ≤ r.D := by
  have h := inv_run_legs p0 up s0 hup es (lock s0 p0) hb
    (by simp [lock]) (by simp [lock]) (by simp [lock]) (by simp [lock]) (by simp [lock])
  simp only [] at h ⊢
  obtain ⟨hU, hD, hs, _, h7⟩ := h
  refine ⟨?_, hs, hU, hD⟩
  generalize run (lock s0 p0) es = r at *
  have hd1 : -up ≤ r.k - p0 := by omega
  have hd2 : r.k - p0 ≤ up := by omega
  rcases Int.natAbs_eq r.s with e | e
  · have hs0 : 0 ≤ r.s := by omega
    have ⟨m1, _⟩ := abs_mul_le r.s (r.k - p0) up hd1 hd2 hs0
    have : up * (r.U + r.D + (r.s.natAbs : Int)) = up * (r.U + r.D) + r.s * up := by
      rw [← e, Int.mul_comm r.s up, ← Int.mul_add]
    rw [this]; omega
  · have hs0 : 0 ≤ -r.s := by omega
    have ⟨_, m2⟩ := abs_mul_le (-r.s) (r.k - p0) up hd1 hd2 hs0
    have : up * (r.U + r.D + (r.s.natAbs : Int)) = up * (r.U + r.D) + (-r.s) * up := by
      rw [← Int.neg_eq_of_add_eq_zero (by omega : r.s + (r.s.natAbs : Int) = 0), Int.mul_comm (-r.s) up, ← Int.mul_add]
    rw [this]
    have : r.s * (r.k - p0) = -((-r.s) * (r.k - p0)) := by rw [Int.neg_mul, Int.neg_neg]
    omega

end Path

/-- **`window_path` with the band only at exits and at the hand-off.** Same conclusion and binders as `window_path`, except that
    `hb` (every step in the band) is replaced by `Path.legBand` (the band where the LP leg moves) and the band at the end. -/
theorem window_path_legs (w l post q p0 p1 σ im minMm fee oi raw E0 E1 feesPrev : Nat) (s0 aL aS wL wS : Int) (es : List Path.Ev)
    (hlock : stressReqN w l p0 σ im minMm fee ≤ E0)
    (hb : Path.legBand p0 (upN p0 σ) (Path.lock s0 p0) es)
    (hk1 : (p0 : Int) - upN p0 σ ≤ (Path.run (Path.lock s0 p0) es).k) (hk2 : (Path.run (Path.lock s0 p0) es).k ≤ p0 + upN p0 σ)
    (hUa : (Path.run (Path.lock s0 p0) es).U ≤ aL)
    (hDa : (Path.run (Path.lock s0 p0) es).D ≤ aS)
    (hwL : s0 + aL ≤ wL) (hwS : aS - s0 ≤ wS) (hl : max (wL + aL) (wS + aS) ≤ l)
    (hbook : 1000000 * (E0 : Int) ≤ 1000000 * (E1 + feesPrev) + (Path.run (Path.lock s0 p0) es).loss)
    (hfees : feesPrev + mReqN q p1 fee ≤ mReqN w (pSigN p0 σ) fee)
    (hp : p1 ≤ pSigN p0 σ) (hpost : post ≤ w) :
    handReqN post q oi raw p1 im minMm fee ≤ E1 := by
  have hd := Path.path_drain_legs p0 (upN p0 σ) s0 (by omega) es hb hk1 hk2
  simp only [] at hd
  obtain ⟨hloss, hs, hU, hD⟩ := hd
  generalize hr : Path.run (Path.lock s0 p0) es = r at *
  have ht := Path.tv_le_lstar s0 r.U r.D aL aS wL wS hU hD hUa hDa hwL hwS
  rw [← hs] at ht
  have hl0 : r.loss ≤ (upN p0 σ : Int) * l := by
    have : (upN p0 σ : Int) * (r.U + r.D + (r.s.natAbs : Int)) ≤ (upN p0 σ : Int) * l :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hcd : l * upN p0 σ ≤ 1000000 * lossN l p0 σ := by
    unfold lossN
    by_cases h0 : l = 0
    · simp [h0]
    · simp only [h0, ite_false]; exact le_mul_cdivN _ _ (by decide)
  have hA : ((l * upN p0 σ : Nat) : Int) = (l : Int) * (upN p0 σ : Int) := Int.natCast_mul _ _
  have hcd' : ((l * upN p0 σ : Nat) : Int) ≤ 1000000 * (lossN l p0 σ : Int) := by omega
  have hdrain : E0 ≤ E1 + lossN l p0 σ + feesPrev := by
    have : (upN p0 σ : Int) * l = (l : Int) * (upN p0 σ : Int) := Int.mul_comm _ _
    have h6 : 1000000 * (E0 : Int) ≤ 1000000 * ((E1 + lossN l p0 σ + feesPrev : Nat) : Int) := by omega
    have := Int.le_of_mul_le_mul_left h6 (by decide)
    exact Int.ofNat_le.mp this
  exact window_handoff w l post q p0 p1 σ im minMm fee oi raw E0 E1 (lossN l p0 σ) feesPrev hlock hdrain (Nat.le_refl _) hfees hp hpost

namespace Anchor

/-- **The check at p0 buys the window around p0 (`window_rewind`).** At an LpWithdraw the LP had leg `s0`, mark `p`, settled equity
    `Enow`; the runtime checked the lock at p0 on its exposure with the re-marked equity `E0` (`hrew`: `E0 ≤ Enow + s0·(p0 − p)/1e6`,
    `eqAt` rounds against the LP). Model the check as a lock at p0 followed by one mark step p0 → p (its loss is `s0·(p0 − p)`). Then
    every later path whose K (the mark plus the funding since the check) is inside the band around p0 at each exit and at the
    hand-off is covered, however far `p` was from p0 (the first step is a mark step, so it needs no band). `hbook` is the existing
    path fact, counted from the check: settled equity at the hand-off + fees ≥ `Enow` − the settle loss since the check. -/
theorem window_rewind (w l post q p0 p p1 σ im minMm fee oi raw E0 Enow E1 feesPrev : Nat) (s0 aL aS wL wS : Int)
    (es : List Path.Ev)
    (hlock : stressReqN w l p0 σ im minMm fee ≤ E0)
    (hrew : 1000000 * (E0 : Int) ≤ 1000000 * Enow + s0 * (p0 - p))
    (hb : Path.legBand p0 (upN p0 σ) (Path.step (Path.lock s0 p0) (.px p)) es)
    (hk1 : (p0 : Int) - upN p0 σ ≤ (Path.run (Path.lock s0 p0) (.px p :: es)).k)
    (hk2 : (Path.run (Path.lock s0 p0) (.px p :: es)).k ≤ p0 + upN p0 σ)
    (hUa : (Path.run (Path.lock s0 p0) (.px p :: es)).U ≤ aL)
    (hDa : (Path.run (Path.lock s0 p0) (.px p :: es)).D ≤ aS)
    (hwL : s0 + aL ≤ wL) (hwS : aS - s0 ≤ wS) (hl : max (wL + aL) (wS + aS) ≤ l)
    (hbook : 1000000 * (Enow : Int) ≤
      1000000 * (E1 + feesPrev) + ((Path.run (Path.lock s0 p0) (.px p :: es)).loss - s0 * (p0 - p)))
    (hfees : feesPrev + mReqN q p1 fee ≤ mReqN w (pSigN p0 σ) fee)
    (hp : p1 ≤ pSigN p0 σ) (hpost : post ≤ w) :
    handReqN post q oi raw p1 im minMm fee ≤ E1 := by
  refine window_path_legs w l post q p0 p1 σ im minMm fee oi raw E0 E1 feesPrev s0 aL aS wL wS (.px p :: es) hlock hb hk1 hk2
    hUa hDa hwL hwS hl ?_ hfees hp hpost
  generalize s0 * ((p0 : Int) - p) = t at *
  omega

/-! ### LP withdrawals and mark moves: the walk is bounded by the headroom at p0 -/

/-- LP state between gated actions (exposure fixed): settled equity ×1e6 `E6`, leg `s`, mark `p`, withdrawn so far `taken`. -/
structure WS where
  E6 : Int
  s : Int
  p : Int
  taken : Nat

/-- `wd a live`: an LpWithdraw of `a` atoms; `live` is the runtime's live-lock verdict (it can only refuse more). `px p`: the mark
    moves (the leg settles `s·(p' − p)`). `fund f`: Core charges funding `f` per unit (longs pay for `f > 0`). -/
inductive WEv where
  | wd (a : Nat) (live : Bool)
  | px (p : Int)
  | fund (f : Int)

/-- Settled equity ×1e6 re-marked to `p0` (the runtime's `eqAt`, exact). -/
def at0 (p0 : Int) (st : WS) : Int := st.E6 + st.s * (p0 - st.p)

/-- One event; `R` is the requirement at p0 on the current exposure (`stressReqN W L* p0 σ …`). A withdrawal lands iff the live lock
    holds and the lock at p0 holds AFTER it. -/
def wstep (p0 : Int) (R : Nat) (st : WS) : WEv → WS
  | .wd a live => if live = true ∧ 1000000 * (R : Int) ≤ at0 p0 st - 1000000 * a then
      { st with E6 := st.E6 - 1000000 * a, taken := st.taken + a } else st
  | .px p' => { st with E6 := st.E6 + st.s * (p' - st.p), p := p' }
  | .fund f => { st with E6 := st.E6 - st.s * f }

def wrun (p0 : Int) (R : Nat) (st : WS) (es : List WEv) : WS := es.foldl (wstep p0 R) st

/-- Funding charged to the leg along a list. -/
def fsum (s : Int) : List WEv → Int
  | [] => 0
  | .fund f :: es => s * f + fsum s es
  | _ :: es => fsum s es

/-- **A mark move does not change the equity at p0.** -/
theorem at0_px (p0 : Int) (R : Nat) (st : WS) (p' : Int) : at0 p0 (wstep p0 R st (.px p')) = at0 p0 st := by
  simp only [at0, wstep]
  have : st.s * (p' - st.p) + st.s * (p0 - p') = st.s * (p0 - st.p) := by rw [← Int.mul_add]; congr 1; omega
  omega

/-- The leg is fixed between gated actions (exits are `req_after_exit`). -/
theorem wrun_s : ∀ (es : List WEv) (p0 : Int) (R : Nat) (st : WS), (wrun p0 R st es).s = st.s
  | [], _, _, _ => rfl
  | e :: es, p0, R, st => by
    have hr : wrun p0 R st (e :: es) = wrun p0 R (wstep p0 R st e) es := rfl
    rw [hr, wrun_s es]
    cases e with
    | wd a live => simp only [wstep]; split <;> rfl
    | px _ => rfl
    | fund _ => rfl

/-- **Conservation.** Equity at p0 + everything withdrawn + funding paid = the start: only withdrawals and funding move it. -/
theorem wrun_conserve : ∀ (es : List WEv) (p0 : Int) (R : Nat) (st : WS),
    at0 p0 (wrun p0 R st es) + 1000000 * ((wrun p0 R st es).taken : Int) + fsum st.s es = at0 p0 st + 1000000 * (st.taken : Int)
  | [], _, _, _ => by simp [wrun, fsum]
  | e :: es, p0, R, st => by
    have hr : wrun p0 R st (e :: es) = wrun p0 R (wstep p0 R st e) es := rfl
    rw [hr]
    have ih := wrun_conserve es p0 R (wstep p0 R st e)
    cases e with
    | wd a live =>
      have hf : fsum st.s (WEv.wd a live :: es) = fsum st.s es := rfl
      rw [hf]
      by_cases hc : live = true ∧ 1000000 * (R : Int) ≤ at0 p0 st - 1000000 * a
      · have e : wstep p0 R st (.wd a live) = { st with E6 := st.E6 - 1000000 * a, taken := st.taken + a } := by
          simp only [wstep]; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        rw [e] at ih ⊢; simp only [at0] at ih ⊢; push_cast at ih; omega
      · have e : wstep p0 R st (.wd a live) = st := by simp only [wstep]; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        rw [e] at ih ⊢; exact ih
    | px p' =>
      have hf : fsum st.s (WEv.px p' :: es) = fsum st.s es := rfl
      rw [hf]; have h0 := at0_px p0 R st p'
      have hs : (wstep p0 R st (.px p')).s = st.s := rfl
      have ht : (wstep p0 R st (.px p')).taken = st.taken := rfl
      rw [hs, ht, h0] at ih; exact ih
    | fund f =>
      have hf : fsum st.s (WEv.fund f :: es) = st.s * f + fsum st.s es := rfl
      rw [hf]
      have hs : (wstep p0 R st (.fund f)).s = st.s := rfl
      have ht : (wstep p0 R st (.fund f)).taken = st.taken := rfl
      rw [hs, ht] at ih
      simp only [at0, wstep] at ih ⊢; omega

/-- No funding in the list. -/
def noFund : List WEv → Prop
  | [] => True
  | .fund _ :: _ => False
  | _ :: es => noFund es

/-- **Withdrawals cannot take the equity at p0 below the requirement at p0.** Over withdrawals and mark moves: once the lock at p0
    holds (or once any withdrawal lands), it holds at the end. -/
theorem lock_kept : ∀ (es : List WEv) (p0 : Int) (R : Nat) (st : WS), noFund es →
    (1000000 * (R : Int) ≤ at0 p0 st ∨ st.taken < (wrun p0 R st es).taken) →
    1000000 * (R : Int) ≤ at0 p0 (wrun p0 R st es)
  | [], _, _, st, _, h => by
    rcases h with h | h
    · exact h
    · simp [wrun] at h
  | e :: es, p0, R, st, hn, h => by
    have hr : wrun p0 R st (e :: es) = wrun p0 R (wstep p0 R st e) es := rfl
    rw [hr] at h ⊢
    cases e with
    | fund f => exact absurd hn (by simp [noFund])
    | px p' =>
      apply lock_kept es p0 R _ hn
      rcases h with h | h
      · left; rw [at0_px]; exact h
      · right; exact h
    | wd a live =>
      apply lock_kept es p0 R _ hn
      simp only [wstep]
      split
      · rename_i hc; left; simp only [at0] at hc ⊢; push_cast at hc; omega
      · simp only [wstep] at h; rename_i hc; simp only [hc, ↓reduceIte] at h; exact h

/-- **The walk bound (r6 ratchet, kernel-checked).** Over ANY sequence of LpWithdraws and mark moves (any marks, any order, any
    live-lock verdicts), the LP takes in total at most its headroom at p0 at the start: `1e6·taken ≤ at0 − 1e6·R`. A mark in the
    LP's favour does not enlarge it (`at0_px`). -/
theorem walk_bound (es : List WEv) (p0 : Int) (R : Nat) (st : WS) (hn : noFund es) (ht : st.taken = 0) :
    1000000 * ((wrun p0 R st es).taken : Int) ≤ max 0 (at0 p0 st - 1000000 * R) := by
  have hc := wrun_conserve es p0 R st
  have hf : fsum st.s es = 0 := by
    clear hc ht
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | fund f => exact absurd hn (by simp [noFund])
      | wd a l => exact ih hn
      | px p => exact ih hn
  rw [hf, ht] at hc
  by_cases h0 : st.taken < (wrun p0 R st es).taken
  · have := lock_kept es p0 R st hn (Or.inr h0); omega
  · have : (wrun p0 R st es).taken = 0 := by omega
    rw [this]; omega

/-- Non-vacuity (kernel-evaluated): the council r6 walk (rc-ratchet PRW: hedged LP, s = 0; headroom at p0 = 100 of 483.599990 USDC on a
    requirement of 1,520.02) with the v8c amounts at 84 / 70.56 / 59.27 / 49.79 / 41.82: the first lands, the five later ones are
    refused: 483,599,990 atoms in total, not 1,369,332,310. -/
theorem walk_instance :
    (wrun 100000000 1520020000 ⟨1000000 * 2003619990, 0, 100000000, 0⟩
      [.wd 483599990 true, .px 84000000, .wd 243584000 true, .px 70560000, .wd 204610560 true, .px 59270000, .wd 171878960 true,
       .px 49790000, .wd 144323520 true, .px 41820000, .wd 121335280 true]).taken = 483599990 := by decide

/-! ### The requirement at p0 falls as holders close -/

theorem imMaxN_mono {w w' : Nat} (p im minMm : Nat) (h : w ≤ w') : imMaxN w p im minMm ≤ imMaxN w' p im minMm := by
  unfold imMaxN
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, show w' ≠ 0 by omega, ite_false]
    have := ExitV7b.mReqN_mono p im h
    have := dustMaxN_mono h
    omega

/-- **The requirement at p0 is monotone in the exposure (W, L*).** -/
theorem req_mono {w w' l l' : Nat} (p0 σ im minMm fee : Nat) (hw : w ≤ w') (hl : l ≤ l') :
    stressReqN w l p0 σ im minMm fee ≤ stressReqN w' l' p0 σ im minMm fee := by
  unfold stressReqN
  by_cases h0 : w = 0
  · simp [h0]
  · simp only [h0, show w' ≠ 0 by omega, ite_false]
    exact Nat.add_le_add (Nat.add_le_add (imMaxN_mono _ im minMm hw) (ExitV7b.mReqN_mono _ fee hw)) (lossN_mono p0 σ hl)

/-- The RC's exposure sides from the signed LP leg `s` and the record + receiver aggregates `aL`, `aS` (`lpHead`). -/
def wLI (s aL : Int) : Int := max 0 (s + aL)
def wSI (s aS : Int) : Int := max 0 (aS - s)
def wI (s aL aS : Int) : Int := max (wLI s aL) (wSI s aS)
def lstarI (s aL aS : Int) : Int := max (wLI s aL + aL) (wSI s aS + aS)

/-- **A long holder's covered exit of `x` never raises W or L*** (the LP buys `x` back: `s + x`, records `aL − x`). -/
theorem exit_long_noninc (s aL aS x : Int) (hx0 : 0 ≤ x) (hx : x ≤ aL) (haS : 0 ≤ aS) :
    wI (s + x) (aL - x) aS ≤ wI s aL aS ∧ lstarI (s + x) (aL - x) aS ≤ lstarI s aL aS := by
  unfold wI lstarI wLI wSI
  constructor <;> omega

/-- ... nor a short holder's (`s − x`, `aS − x`). -/
theorem exit_short_noninc (s aL aS x : Int) (hx0 : 0 ≤ x) (hx : x ≤ aS) (haL : 0 ≤ aL) :
    wI (s - x) aL (aS - x) ≤ wI s aL aS ∧ lstarI (s - x) aL (aS - x) ≤ lstarI s aL aS := by
  unfold wI lstarI wLI wSI
  constructor <;> omega

/-- **The requirement at p0 after a covered exit is at most the one before** (liveness: what the r8 XGR hold locked is released as
    exposure leaves). -/
theorem req_after_exit (s aL aS x : Int) (p0 σ im minMm fee : Nat) (hx0 : 0 ≤ x) (hx : x ≤ aL) (haS : 0 ≤ aS) :
    stressReqN (wI (s + x) (aL - x) aS).toNat (lstarI (s + x) (aL - x) aS).toNat p0 σ im minMm fee ≤
      stressReqN (wI s aL aS).toNat (lstarI s aL aS).toNat p0 σ im minMm fee := by
  have ⟨h1, h2⟩ := exit_long_noninc s aL aS x hx0 hx haS
  exact req_mono p0 σ im minMm fee (by omega) (by omega)

/-- Numbers (kernel-evaluated) on the rc-ratchet market S (im 30%, fee 0.1%, minMm 1 USDC, σ 20%, p0 = 100 USDC): the requirement at p0
    for the r8 XGR state after eve's close and her 1-atom hold (alice 2 u + 1 atom long against the LP: W = L* = 2,000,001) is
    112.240059 USDC; at the peak of that row (eve's 177.776336 u + alice's 2 u: W = L* = 179,776,336) it was 10,089.048067 USDC. v8d kept
    the peak's headroom as the budget (0.04 USDC); v8e asks for the first number once eve has closed. -/
theorem xgr_numbers :
    stressReqN 2000001 2000001 100000000 2000 3000 1000000 10 = 112240059 ∧
    stressReqN 179776336 179776336 100000000 2000 3000 1000000 10 = 10089048067 := by
  constructor <;> decide

end Anchor

/-! ## v8f: the anchor RANGE (BRIEF-v8f, PREREVIEW-v8e HIGH-1 / HIGH-2 / mirror route / hedged-to-directional)

The runtime (`RiskController.rangeTouch`, `rangeOk`) keeps `[lo, hi]` = the lowest and highest marks of the gated fills with an
opening part since records were last flat (`range_extends`), and asks the lock PLUS an exit charge at both ends. This section proves,
in an exact model scaled ×1e14 (`reqX`, `chX`, `eqX`): the two ends suffice (`range_lock`: requirement and charge convex in the mark,
equity affine); covered exits inside the band `Q = [lo(1 − σ), hi(1 + σ)]` (`exit_long`, `exit_short`), mark moves (`eqX_px`) and
SyncRec (`sync_keeps`) keep the lock at every mark; over a run of all of these plus gated withdrawals / fills the lock holds at every
mark of the final range (`run_inv`), and what the LP takes is bounded at every such mark (`walk_bound_range`). The runtime's rounding
is on the safe side (`req_sound`, `charge_sound`, `check_sound`). Out of scope (stated in docs/risk-spec-2.11.md "What holds"):
funding, exits outside `Q`, a σ lowering by riskAuth, Drain case 3. -/

namespace Range

/-- Scaled convexity of `f` on `[lo, hi]`: `(hi − lo)·f(x) ≤ (hi − x)·f(lo) + (x − lo)·f(hi)`. -/
def Conv (f : Int → Int) (lo hi : Int) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → (hi - lo) * f x ≤ (hi - x) * f lo + (x - lo) * f hi

theorem conv_affine (a b lo hi : Int) : Conv (fun x => a * x + b) lo hi := by
  intro x _ _
  simp only
  have : (hi - lo) * (a * x + b) = (hi - x) * (a * lo + b) + (x - lo) * (a * hi + b) := by grind
  omega

theorem conv_add {f g : Int → Int} {lo hi : Int} (hf : Conv f lo hi) (hg : Conv g lo hi) :
    Conv (fun x => f x + g x) lo hi := by
  intro x h1 h2
  have a := hf x h1 h2; have b := hg x h1 h2
  simp only [Int.mul_add]; omega

theorem conv_smul {f : Int → Int} {lo hi : Int} (c : Int) (hc : 0 ≤ c) (hf : Conv f lo hi) :
    Conv (fun x => c * f x) lo hi := by
  intro x h1 h2
  simp only
  have a := Int.mul_le_mul_of_nonneg_left (hf x h1 h2) hc
  have e1 : c * ((hi - lo) * f x) = (hi - lo) * (c * f x) := by grind
  have e2 : c * ((hi - x) * f lo + (x - lo) * f hi) = (hi - x) * (c * f lo) + (x - lo) * (c * f hi) := by grind
  omega

theorem conv_max {f g : Int → Int} {lo hi : Int} (hf : Conv f lo hi) (hg : Conv g lo hi) :
    Conv (fun x => max (f x) (g x)) lo hi := by
  intro x h1 h2
  have a := hf x h1 h2; have b := hg x h1 h2
  have c1 := Int.mul_le_mul_of_nonneg_left (Int.le_max_left (f lo) (g lo)) (show 0 ≤ hi - x by omega)
  have c2 := Int.mul_le_mul_of_nonneg_left (Int.le_max_right (f lo) (g lo)) (show 0 ≤ hi - x by omega)
  have c3 := Int.mul_le_mul_of_nonneg_left (Int.le_max_left (f hi) (g hi)) (show 0 ≤ x - lo by omega)
  have c4 := Int.mul_le_mul_of_nonneg_left (Int.le_max_right (f hi) (g hi)) (show 0 ≤ x - lo by omega)
  simp only
  rcases Int.le_total (g x) (f x) with h | h
  · rw [Int.max_eq_left h]; omega
  · rw [Int.max_eq_right h]; omega

/-- **Endpoints suffice.** A convex requirement below an affine equity at both ends of `[lo, hi]` is below it on the whole range. -/
theorem endpoints {r : Int → Int} {lo hi : Int} (a b : Int) (hr : Conv r lo hi) (hlo : r lo ≤ a * lo + b) (hhi : r hi ≤ a * hi + b) :
    ∀ x, lo ≤ x → x ≤ hi → r x ≤ a * x + b := by
  intro x h1 h2
  by_cases he : lo = hi
  · subst he; have : x = lo := by omega
    subst this; exact hlo
  have c := hr x h1 h2
  have d1 := Int.mul_le_mul_of_nonneg_left hlo (show 0 ≤ hi - x by omega)
  have d2 := Int.mul_le_mul_of_nonneg_left hhi (show 0 ≤ x - lo by omega)
  have e : (hi - x) * (a * lo + b) + (x - lo) * (a * hi + b) = (hi - lo) * (a * x + b) := by grind
  have : (hi - lo) * r x ≤ (hi - lo) * (a * x + b) := by omega
  exact Int.le_of_mul_le_mul_left this (by omega)


theorem conv_congr {f g : Int → Int} {lo hi : Int} (h : ∀ x, f x = g x) (hg : Conv g lo hi) : Conv f lo hi := by
  intro x h1 h2; rw [h x, h lo, h hi]; exact hg x h1 h2

/-! ### The exact model (scale 1e14 per atom; σ, im, fee in bps; sizes in 1e6 units; prices in atoms) -/

/-- Worst-case dust margin (`dustMaxN`). -/
def dustI (W : Int) : Int := if W ≤ 0 then 0 else (W - 1) / 2000000 + 1

/-- The exact requirement at mark `x` (×1e14): IM (worst-case dust, minMm floor) + buyer fee at `x(1 + σ)` on `W`, plus the loss
    `L*·x·σ` over the band. `stressReqN` rounds each piece up (`req_sound`). -/
def reqX (σ im fee mm W L x : Int) : Int :=
  if W ≤ 0 then 0 else max (W * im * (10000 + σ) * x + 100000000000000 * dustI W) (100000000000000 * mm) +
    W * fee * (10000 + σ) * x + L * σ * 10000 * x

/-- The exact exit charge at `x` (×1e14): a long record can exit up to `hi(1 + σ)`, a short one down to `lo(1 − σ)`; the charge is
    what that costs the LP beyond the stressed move from `x` (`rangeCharge` rounds it up, `charge_sound`). -/
def chX (σ lo hi aL aS x : Int) : Int :=
  aL * 10000 * max 0 ((hi - x) * (10000 + σ)) + aS * 10000 * max 0 ((x - lo) * (10000 - σ))

/-- The LP's equity re-marked to `x` (×1e14): settled `E` at mark `p` plus the leg `s` moved to `x` (`eqAt`, exact). -/
def eqX (E s p x : Int) : Int := E + s * (x - p) * 100000000

/-- The lock at `x` for exposure (`s`, `aL`, `aS`) and range `[lo, hi]`. -/
def lockX (σ im fee mm lo hi E s p aL aS x : Int) : Prop :=
  reqX σ im fee mm (Anchor.wI s aL aS) (Anchor.lstarI s aL aS) x + chX σ lo hi aL aS x ≤ eqX E s p x

instance (σ im fee mm lo hi E s p aL aS x : Int) : Decidable (lockX σ im fee mm lo hi E s p aL aS x) :=
  inferInstanceAs (Decidable (_ ≤ _))

theorem reqX_conv (σ im fee mm W L lo hi : Int) : Conv (reqX σ im fee mm W L) lo hi := by
  by_cases hW : W ≤ 0
  · exact conv_congr (fun x => by simp [reqX, hW]) (conv_affine 0 0 lo hi)
  · refine conv_congr (g := fun x => max ((W * im * (10000 + σ)) * x + 100000000000000 * dustI W) (0 * x + 100000000000000 * mm) +
        ((W * fee * (10000 + σ) + L * σ * 10000) * x + 0)) (fun x => ?_) (conv_add (conv_max (conv_affine _ _ _ _) (conv_affine _ _ _ _)) (conv_affine _ _ _ _))
    simp only [reqX, hW, ite_false]
    have : W * fee * (10000 + σ) * x + L * σ * 10000 * x = (W * fee * (10000 + σ) + L * σ * 10000) * x + 0 := by grind
    rw [Int.zero_mul, Int.zero_add]; omega

theorem chX_conv (σ lo hi aL aS a b : Int) (haL : 0 ≤ aL) (haS : 0 ≤ aS) : Conv (chX σ lo hi aL aS) a b := by
  refine conv_congr (g := fun x => aL * 10000 * max (0 * x + 0) ((-(10000 + σ)) * x + hi * (10000 + σ)) +
      aS * 10000 * max (0 * x + 0) ((10000 - σ) * x + (-(lo * (10000 - σ))))) (fun x => ?_)
    (conv_add (conv_smul _ (by omega) (conv_max (conv_affine _ _ _ _) (conv_affine _ _ _ _)))
      (conv_smul _ (by omega) (conv_max (conv_affine _ _ _ _) (conv_affine _ _ _ _))))
  simp only [chX, Int.zero_mul, Int.zero_add]
  have e1 : (hi - x) * (10000 + σ) = (-(10000 + σ)) * x + hi * (10000 + σ) := by grind
  have e2 : (x - lo) * (10000 - σ) = (10000 - σ) * x + (-(lo * (10000 - σ))) := by grind
  rw [e1, e2]

/-- **The range lock: the two ends suffice.** If the lock holds at `lo` and at `hi`, it holds at every mark in `[lo, hi]` (the
    requirement and the charge are convex in the mark, the re-marked equity is affine). -/
theorem range_lock (σ im fee mm lo hi E s p aL aS : Int) (haL : 0 ≤ aL) (haS : 0 ≤ aS)
    (hlo : lockX σ im fee mm lo hi E s p aL aS lo) (hhi : lockX σ im fee mm lo hi E s p aL aS hi) :
    ∀ x, lo ≤ x → x ≤ hi → lockX σ im fee mm lo hi E s p aL aS x := by
  have hc := conv_add (reqX_conv σ im fee mm (Anchor.wI s aL aS) (Anchor.lstarI s aL aS) lo hi) (chX_conv σ lo hi aL aS lo hi haL haS)
  have he : ∀ y, eqX E s p y = (s * 100000000) * y + (E - s * p * 100000000) := fun y => by unfold eqX; grind
  intro x h1 h2
  unfold lockX at hlo hhi ⊢
  rw [he] at hlo hhi ⊢
  exact endpoints (r := fun y => reqX σ im fee mm (Anchor.wI s aL aS) (Anchor.lstarI s aL aS) y + chX σ lo hi aL aS y) _ _ hc hlo hhi x h1 h2

/-! ### What the unchecked operations do to the lock at a fixed mark `x` -/

theorem dustI_mono {W W' : Int} (h : W' ≤ W) : dustI W' ≤ dustI W := by
  unfold dustI; split <;> split <;> omega

/-- The requirement at `x` falls by at least `u·x·σ` when W does not rise and L* falls by `u`. -/
theorem reqX_shift (σ im fee mm W W' L L' u x : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hmm : 0 ≤ mm) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hWW : W' ≤ W) (hL' : 0 ≤ L') (hLL : L' + u ≤ L) (hz : W ≤ 0 → u = 0) :
    reqX σ im fee mm W' L' x + u * σ * 10000 * x ≤ reqX σ im fee mm W L x := by
  have hP : 0 ≤ (10000 + σ) * x := Int.mul_nonneg (by omega) hx
  have hQ : 0 ≤ σ * 10000 * x := Int.mul_nonneg (Int.mul_nonneg hσ (by omega)) hx
  have e1 : ∀ V k : Int, V * k * (10000 + σ) * x = V * (k * ((10000 + σ) * x)) := fun V k => by grind
  have e2 : ∀ V : Int, V * σ * 10000 * x = V * (σ * 10000 * x) := fun V => by grind
  have m1 := Int.mul_le_mul_of_nonneg_right hWW (Int.mul_nonneg him hP)
  have m2 := Int.mul_le_mul_of_nonneg_right hWW (Int.mul_nonneg hfee hP)
  have m3 := Int.mul_le_mul_of_nonneg_right hLL hQ
  have m4 : 0 ≤ L' * (σ * 10000 * x) := Int.mul_nonneg hL' hQ
  have hd := dustI_mono hWW
  unfold reqX
  rw [e1 W' im, e1 W im, e1 W' fee, e1 W fee, e2 L', e2 L, e2 u]
  generalize (10000 + σ) * x = P at *
  generalize σ * 10000 * x = Q at *
  have m3' : L' * Q + u * Q ≤ L * Q := by rw [← Int.add_mul]; exact m3
  by_cases h : W ≤ 0
  · have := hz h; subst this
    simp only [show W' ≤ 0 by omega, h, ite_true, Int.zero_mul, Int.add_zero]; exact Int.le_refl _
  · simp only [h, ite_false]
    by_cases h' : W' ≤ 0
    · simp only [h', ite_true]
      have n1 : 0 ≤ W * (fee * P) := Int.mul_nonneg (by omega) (Int.mul_nonneg hfee hP)
      have : 0 ≤ dustI W := by unfold dustI; split <;> omega
      omega
    · simp only [h', ite_false]; omega

/-- **A long holder's exit inside the band keeps the lock at every mark.** The LP buys `u` back at `q` (mark `p`):
    `s + u`, records `aL − u`, settled equity `E + u·(p − q)`. If `q ≤ hi(1 + σ)` the lock at any `x ≥ 0` survives: the trade
    costs at most what the charge and the released loss had reserved. -/
theorem exit_long (σ im fee mm lo hi E s p aL aS u q x : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hmm : 0 ≤ mm)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (huL : u ≤ aL) (haS : 0 ≤ aS) (hq : q * 10000 ≤ hi * (10000 + σ))
    (h : lockX σ im fee mm lo hi E s p aL aS x) :
    lockX σ im fee mm lo hi (E + u * (p - q) * 100000000) (s + u) p (aL - u) aS x := by
  have ⟨hw, _⟩ := Anchor.exit_long_noninc s aL aS u hu huL haS
  have hl : Anchor.lstarI (s + u) (aL - u) aS + u ≤ Anchor.lstarI s aL aS := by
    unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hl0 : 0 ≤ Anchor.lstarI (s + u) (aL - u) aS := by unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hz : Anchor.wI s aL aS ≤ 0 → u = 0 := by unfold Anchor.wI Anchor.wLI Anchor.wSI; omega
  have hr := reqX_shift σ im fee mm _ _ _ _ u x hσ him hfee hmm hx hu hw hl0 hl hz
  unfold lockX at h ⊢
  have hm : (hi - x) * (10000 + σ) ≤ max 0 ((hi - x) * (10000 + σ)) := Int.le_max_right _ _
  have ex : (hi - x) * (10000 + σ) = hi * (10000 + σ) - x * 10000 - σ * x := by grind
  have hin : 0 ≤ (x - q) * 10000 + σ * x + max 0 ((hi - x) * (10000 + σ)) := by omega
  have key := Int.mul_nonneg hu hin
  have e3 : u * ((x - q) * 10000 + σ * x + max 0 ((hi - x) * (10000 + σ))) * 10000 =
      u * σ * 10000 * x + u * 10000 * max 0 ((hi - x) * (10000 + σ)) + u * (x - q) * 100000000 := by grind
  have e4 : chX σ lo hi (aL - u) aS x + u * 10000 * max 0 ((hi - x) * (10000 + σ)) = chX σ lo hi aL aS x := by unfold chX; grind
  have e5 : eqX (E + u * (p - q) * 100000000) (s + u) p x = eqX E s p x + u * (x - q) * 100000000 := by unfold eqX; grind
  rw [e5]
  have : 0 ≤ u * ((x - q) * 10000 + σ * x + max 0 ((hi - x) * (10000 + σ))) * 10000 := Int.mul_nonneg key (by omega)
  omega

/-- **... and a short holder's** (the LP sells `v` at `q`: `s − v`, `aS − v`, `E + v·(q − p)`; band `q ≥ lo(1 − σ)`). -/
theorem exit_short (σ im fee mm lo hi E s p aL aS v q x : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hmm : 0 ≤ mm)
    (hx : 0 ≤ x) (hv : 0 ≤ v) (hvS : v ≤ aS) (haL : 0 ≤ aL) (hq : lo * (10000 - σ) ≤ q * 10000)
    (h : lockX σ im fee mm lo hi E s p aL aS x) :
    lockX σ im fee mm lo hi (E + v * (q - p) * 100000000) (s - v) p aL (aS - v) x := by
  have ⟨hw, _⟩ := Anchor.exit_short_noninc s aL aS v hv hvS haL
  have hl : Anchor.lstarI (s - v) aL (aS - v) + v ≤ Anchor.lstarI s aL aS := by
    unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hl0 : 0 ≤ Anchor.lstarI (s - v) aL (aS - v) := by unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hz : Anchor.wI s aL aS ≤ 0 → v = 0 := by unfold Anchor.wI Anchor.wLI Anchor.wSI; omega
  have hr := reqX_shift σ im fee mm _ _ _ _ v x hσ him hfee hmm hx hv hw hl0 hl hz
  unfold lockX at h ⊢
  have hm : (x - lo) * (10000 - σ) ≤ max 0 ((x - lo) * (10000 - σ)) := Int.le_max_right _ _
  have ex : (x - lo) * (10000 - σ) = x * 10000 - σ * x - lo * (10000 - σ) := by grind
  have hin : 0 ≤ (q - x) * 10000 + σ * x + max 0 ((x - lo) * (10000 - σ)) := by omega
  have key := Int.mul_nonneg hv hin
  have e3 : v * ((q - x) * 10000 + σ * x + max 0 ((x - lo) * (10000 - σ))) * 10000 =
      v * σ * 10000 * x + v * 10000 * max 0 ((x - lo) * (10000 - σ)) + v * (q - x) * 100000000 := by grind
  have e4 : chX σ lo hi aL (aS - v) x + v * 10000 * max 0 ((x - lo) * (10000 - σ)) = chX σ lo hi aL aS x := by unfold chX; grind
  have e5 : eqX (E + v * (q - p) * 100000000) (s - v) p x = eqX E s p x + v * (q - x) * 100000000 := by unfold eqX; grind
  rw [e5]
  have : 0 ≤ v * ((q - x) * 10000 + σ * x + max 0 ((x - lo) * (10000 - σ))) * 10000 := Int.mul_nonneg key (by omega)
  omega

/-- **A mark move does not change the equity at `x`** (the leg settles `s·(p' − p)`). -/
theorem eqX_px (E s p p' x : Int) : eqX (E + s * (p' - p) * 100000000) s p' x = eqX E s p x := by unfold eqX; grind

/-- **SyncRec (records closed elsewhere: `aL`, `aS` fall, leg and equity unchanged) keeps the lock at every mark.** -/
theorem sync_keeps (σ im fee mm lo hi E s p aL aS aL' aS' x : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee)
    (hmm : 0 ≤ mm) (hx : 0 ≤ x) (h1 : 0 ≤ aL') (h2 : aL' ≤ aL) (h3 : 0 ≤ aS') (h4 : aS' ≤ aS)
    (h : lockX σ im fee mm lo hi E s p aL aS x) : lockX σ im fee mm lo hi E s p aL' aS' x := by
  have hw : Anchor.wI s aL' aS' ≤ Anchor.wI s aL aS := by unfold Anchor.wI Anchor.wLI Anchor.wSI; omega
  have hl : Anchor.lstarI s aL' aS' + 0 ≤ Anchor.lstarI s aL aS := by unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hl0 : 0 ≤ Anchor.lstarI s aL' aS' := by unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hr := reqX_shift σ im fee mm _ _ _ _ 0 x hσ him hfee hmm hx (Int.le_refl 0) hw hl0 hl (fun _ => rfl)
  unfold lockX at h ⊢
  have c1 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right h2 (show (0:Int) ≤ 10000 by omega))
    (Int.le_max_left 0 ((hi - x) * (10000 + σ)))
  have c2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right h4 (show (0:Int) ≤ 10000 by omega))
    (Int.le_max_left 0 ((x - lo) * (10000 - σ)))
  simp only [Int.zero_mul, Int.zero_mul, Int.add_zero] at hr
  unfold chX at h ⊢; omega

/-! ### A run: withdrawals, mark moves, exits, SyncRec and gated fills -/

/-- RC/LP state between events: LP settled equity ×1e14 `E`, leg `s`, mark `p`, record aggregates `aL`, `aS`, the range `[lo, hi]`,
    withdrawn `taken` (atoms), and the LP's non-withdrawal flows re-marked to `x`, accumulated as the affine `fa·x + fb`. -/
structure RS where
  E : Int
  s : Int
  p : Int
  aL : Int
  aS : Int
  lo : Int
  hi : Int
  taken : Int
  fa : Int
  fb : Int

/-- `wd a`: LpWithdraw (lands iff the lock after it holds at `lo` and at `hi`: `rangeOk`). `px p`: mark move. `exL u q` / `exS v q`:
    a covered exit at `q` (ungated). `sync aL aS`: SyncRec. `fill E s p aL aS lo hi`: a gated fill, Drain case 0/4 or σ raise in
    abstract: ANY new equity, leg, exposure and range, landing iff the new range contains the old one and the lock holds at both of
    its ends (`pfgLpGate` / `rangeOk`). -/
inductive REv where
  | wd (a : Int)
  | px (p : Int)
  | exL (u q : Int)
  | exS (v q : Int)
  | sync (aL aS : Int)
  | fill (E s p aL aS lo hi : Int)

def lk (σ im fee mm : Int) (st : RS) (x : Int) : Prop := lockX σ im fee mm st.lo st.hi st.E st.s st.p st.aL st.aS x

instance (σ im fee mm : Int) (st : RS) (x : Int) : Decidable (lk σ im fee mm st x) :=
  inferInstanceAs (Decidable (lockX _ _ _ _ _ _ _ _ _ _ _ _))

def rstep (σ im fee mm : Int) (st : RS) : REv → RS
  | .wd a => if 0 ≤ a ∧ lk σ im fee mm { st with E := st.E - a * 100000000000000 } st.lo ∧
        lk σ im fee mm { st with E := st.E - a * 100000000000000 } st.hi then
      { st with E := st.E - a * 100000000000000, taken := st.taken + a } else st
  | .px p' => { st with E := st.E + st.s * (p' - st.p) * 100000000, p := p' }
  | .exL u q => if 0 ≤ u ∧ u ≤ st.aL then
      { st with E := st.E + u * (st.p - q) * 100000000, s := st.s + u, aL := st.aL - u, fa := st.fa + u * 100000000, fb := st.fb - u * q * 100000000 } else st
  | .exS v q => if 0 ≤ v ∧ v ≤ st.aS then
      { st with E := st.E + v * (q - st.p) * 100000000, s := st.s - v, aS := st.aS - v, fa := st.fa - v * 100000000, fb := st.fb + v * q * 100000000 } else st
  | .sync aL' aS' => if 0 ≤ aL' ∧ aL' ≤ st.aL ∧ 0 ≤ aS' ∧ aS' ≤ st.aS then { st with aL := aL', aS := aS' } else st
  | .fill E' s' p' aL' aS' lo' hi' =>
    let n : RS := { st with E := E', s := s', p := p', aL := aL', aS := aS', lo := lo', hi := hi', fa := st.fa + (s' - st.s) * 100000000, fb := st.fb + (E' - s' * p' * 100000000) - (st.E - st.s * st.p * 100000000) }
    if 0 ≤ aL' ∧ 0 ≤ aS' ∧ 0 ≤ lo' ∧ lo' ≤ st.lo ∧ st.hi ≤ hi' ∧ lk σ im fee mm n lo' ∧ lk σ im fee mm n hi' then n else st

def rrun (σ im fee mm : Int) (st : RS) (es : List REv) : RS := es.foldl (rstep σ im fee mm) st

/-- Every exit in the run is inside the band `Q = [lo(1 − σ), hi(1 + σ)]` of the range current at the exit. -/
def inQ (σ im fee mm : Int) : RS → List REv → Prop
  | _, [] => True
  | st, e :: es => (match e with
      | .exL _ q => q * 10000 ≤ st.hi * (10000 + σ)
      | .exS _ q => st.lo * (10000 - σ) ≤ q * 10000
      | _ => True) ∧ inQ σ im fee mm (rstep σ im fee mm st e) es

/-- The invariant: nonnegative aggregates, `0 ≤ lo ≤ hi`, and the lock at every mark of the range. -/
def Inv (σ im fee mm : Int) (st : RS) : Prop :=
  0 ≤ st.aL ∧ 0 ≤ st.aS ∧ 0 ≤ st.lo ∧ st.lo ≤ st.hi ∧ ∀ x, st.lo ≤ x → x ≤ st.hi → lk σ im fee mm st x

theorem inv_step (σ im fee mm : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hmm : 0 ≤ mm) (st : RS) (e : REv)
    (hq : match e with
      | .exL _ q => q * 10000 ≤ st.hi * (10000 + σ)
      | .exS _ q => st.lo * (10000 - σ) ≤ q * 10000
      | _ => True)
    (h : Inv σ im fee mm st) : Inv σ im fee mm (rstep σ im fee mm st e) ∧
      (rstep σ im fee mm st e).lo ≤ st.lo ∧ st.hi ≤ (rstep σ im fee mm st e).hi := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases e with
  | wd a =>
    simp only [rstep]; split
    · rename_i hc; obtain ⟨_, hl, hh⟩ := hc
      exact ⟨⟨h1, h2, h3, h4, fun x a b => range_lock σ im fee mm _ _ _ _ _ _ _ h1 h2 hl hh x a b⟩, Int.le_refl _, Int.le_refl _⟩
    · exact ⟨⟨h1, h2, h3, h4, h5⟩, Int.le_refl _, Int.le_refl _⟩
  | px p' =>
    refine ⟨⟨h1, h2, h3, h4, fun x a b => ?_⟩, Int.le_refl _, Int.le_refl _⟩
    have := h5 x a b; simp only [lk, lockX, rstep] at this ⊢; rw [eqX_px]; exact this
  | exL u q =>
    simp only [rstep]; split
    · rename_i hc
      refine ⟨⟨by simp only; omega, h2, h3, h4, fun x a b => ?_⟩, Int.le_refl _, Int.le_refl _⟩
      exact exit_long σ im fee mm _ _ _ _ _ _ _ u q x hσ him hfee hmm (by have := a; simp only at this; omega) hc.1 hc.2 h2 hq (h5 x a b)
    · exact ⟨⟨h1, h2, h3, h4, h5⟩, Int.le_refl _, Int.le_refl _⟩
  | exS v q =>
    simp only [rstep]; split
    · rename_i hc
      refine ⟨⟨h1, by simp only; omega, h3, h4, fun x a b => ?_⟩, Int.le_refl _, Int.le_refl _⟩
      exact exit_short σ im fee mm _ _ _ _ _ _ _ v q x hσ him hfee hmm (by have := a; simp only at this; omega) hc.1 hc.2 h1 hq (h5 x a b)
    · exact ⟨⟨h1, h2, h3, h4, h5⟩, Int.le_refl _, Int.le_refl _⟩
  | sync aL' aS' =>
    simp only [rstep]; split
    · rename_i hc
      refine ⟨⟨hc.1, hc.2.2.1, h3, h4, fun x a b => ?_⟩, Int.le_refl _, Int.le_refl _⟩
      exact sync_keeps σ im fee mm _ _ _ _ _ _ _ aL' aS' x hσ him hfee hmm (by have := a; simp only at this; omega) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 (h5 x a b)
    · exact ⟨⟨h1, h2, h3, h4, h5⟩, Int.le_refl _, Int.le_refl _⟩
  | fill E' s' p' aL' aS' lo' hi' =>
    simp only [rstep]; split
    · rename_i hc; obtain ⟨c1, c2, c0, c3, c4, c5, c6⟩ := hc
      exact ⟨⟨c1, c2, by simp only; omega, by simp only; omega,
        fun x a b => range_lock σ im fee mm _ _ _ _ _ _ _ c1 c2 c5 c6 x a b⟩, c3, c4⟩
    · exact ⟨⟨h1, h2, h3, h4, h5⟩, Int.le_refl _, Int.le_refl _⟩

/-- **I-A2 over a run (kernel-checked).** From a state where the range lock holds, over ANY sequence of LpWithdraws, mark moves (any
    marks), SyncRecs, gated fills / Drains / σ raises, and covered exits inside the band of the range current at the exit: the lock
    holds at the end at every mark of the final range, for the final exposure; and the range only grows (so every mark it held
    stays covered). No step checks an exit. Funding is out of scope (as `Anchor.walk_bound`). -/
theorem run_inv (σ im fee mm : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hmm : 0 ≤ mm) :
    ∀ (es : List REv) (st : RS), Inv σ im fee mm st → inQ σ im fee mm st es →
      Inv σ im fee mm (rrun σ im fee mm st es) ∧ (rrun σ im fee mm st es).lo ≤ st.lo ∧ st.hi ≤ (rrun σ im fee mm st es).hi
  | [], st, h, _ => ⟨h, Int.le_refl _, Int.le_refl _⟩
  | e :: es, st, h, hq => by
    have hr : rrun σ im fee mm st (e :: es) = rrun σ im fee mm (rstep σ im fee mm st e) es := rfl
    rw [hr]
    obtain ⟨h1, l1, u1⟩ := inv_step σ im fee mm hσ him hfee hmm st e hq.1 h
    obtain ⟨h2, l2, u2⟩ := run_inv σ im fee mm hσ him hfee hmm es _ h1 hq.2
    exact ⟨h2, by omega, by omega⟩

/-- **Conservation at a mark `x`.** The LP's equity at `x` + everything withdrawn = the start + its non-withdrawal flows at `x`
    (exit trades `u·(x − q)`, fills' equity changes), over any run. -/
theorem run_conserve (σ im fee mm x : Int) : ∀ (es : List REv) (st : RS),
    eqX (rrun σ im fee mm st es).E (rrun σ im fee mm st es).s (rrun σ im fee mm st es).p x
      + (rrun σ im fee mm st es).taken * 100000000000000 - ((rrun σ im fee mm st es).fa * x + (rrun σ im fee mm st es).fb) =
    eqX st.E st.s st.p x + st.taken * 100000000000000 - (st.fa * x + st.fb)
  | [], _ => rfl
  | e :: es, st => by
    have hr : rrun σ im fee mm st (e :: es) = rrun σ im fee mm (rstep σ im fee mm st e) es := rfl
    rw [hr, run_conserve σ im fee mm x es]
    cases e with
    | wd a => simp only [rstep]; split <;> simp only [eqX] <;> grind
    | px p' => simp only [rstep, eqX]; grind
    | exL u q => simp only [rstep]; split <;> simp only [eqX] <;> grind
    | exS v q => simp only [rstep]; split <;> simp only [eqX] <;> grind
    | sync _ _ => simp only [rstep]; split <;> rfl
    | fill E' s' p' aL' aS' lo' hi' => simp only [rstep]; split <;> simp only [eqX] <;> grind

/-- **The walk bound over a run with exits and gated fills.** Started from `taken = 0`, no flows, and the lock, for every mark `x`
    of the FINAL range: `1e14·taken ≤ equity at x at the start + the flows at x − (requirement + charge) at x on the final exposure`.
    The LP can take only what leaves the lock at every mark of the range for the exposure that is still open. -/
theorem walk_bound_range (σ im fee mm : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hmm : 0 ≤ mm)
    (es : List REv) (st : RS) (h : Inv σ im fee mm st) (hq : inQ σ im fee mm st es) (ht : st.taken = 0) (hfa : st.fa = 0)
    (hfb : st.fb = 0) (x : Int) (h1 : (rrun σ im fee mm st es).lo ≤ x) (h2 : x ≤ (rrun σ im fee mm st es).hi) :
    let f := rrun σ im fee mm st es
    f.taken * 100000000000000 ≤ eqX st.E st.s st.p x + (f.fa * x + f.fb) -
      (reqX σ im fee mm (Anchor.wI f.s f.aL f.aS) (Anchor.lstarI f.s f.aL f.aS) x + chX σ f.lo f.hi f.aL f.aS x) := by
  intro f
  have hc := run_conserve σ im fee mm x es st
  have hi := (run_inv σ im fee mm hσ him hfee hmm es st h hq).1.2.2.2.2 x h1 h2
  simp only [lk, lockX] at hi
  rw [ht, hfa, hfb] at hc
  simp only [f]; omega

/-! ### Rounding: the runtime's checks are at least the exact model (`req_sound`, `charge_sound`), with an explicit slack the other way -/

theorem mReq_ge (w p bps : Nat) : w * p * bps ≤ 10000000000 * mReqN w p bps := by
  unfold mReqN
  split
  · rename_i h; subst h; simp
  · have h1 := le_mul_cdivN (w * p) 1000000 (by decide)
    have h2 := le_mul_cdivN (cdivN (w * p) 1000000 * bps) 10000 (by decide)
    have a := Nat.mul_le_mul_right bps h1
    have b := Nat.mul_le_mul_left 1000000 h2
    have e1 : 1000000 * cdivN (w * p) 1000000 * bps = 1000000 * (cdivN (w * p) 1000000 * bps) := by grind
    have e2 : 1000000 * (10000 * cdivN (cdivN (w * p) 1000000 * bps) 10000) =
      10000000000 * cdivN (cdivN (w * p) 1000000 * bps) 10000 := by grind
    omega

theorem pSig_ge (x σ : Nat) : x * (10000 + σ) ≤ 10000 * pSigN x σ := by
  unfold pSigN upN
  have := le_mul_cdivN (x * σ) 10000 (by decide)
  have e : x * (10000 + σ) = 10000 * x + x * σ := by grind
  omega

theorem mReq_ge_x (w x σ bps : Nat) : w * bps * (10000 + σ) * x ≤ 100000000000000 * mReqN w (pSigN x σ) bps := by
  have a := mReq_ge w (pSigN x σ) bps
  have b := Nat.mul_le_mul_left (w * bps) (pSig_ge x σ)
  have e1 : w * bps * (10000 + σ) * x = w * bps * (x * (10000 + σ)) := by grind
  have e2 : w * bps * (10000 * pSigN x σ) = 10000 * (w * pSigN x σ * bps) := by grind
  rw [e1]; omega

theorem loss_ge (l x σ : Nat) : l * σ * 10000 * x ≤ 100000000000000 * lossN l x σ := by
  unfold lossN
  split
  · rename_i h; subst h; simp
  · have a := le_mul_cdivN (l * upN x σ) 1000000 (by decide)
    have b := le_mul_cdivN (x * σ) 10000 (by decide)
    have c := Nat.mul_le_mul_left (l * 10000) b
    have e1 : l * σ * 10000 * x = l * 10000 * (x * σ) := by grind
    have e2 : l * 10000 * (10000 * cdivN (x * σ) 10000) = 100000000 * (l * upN x σ) := by unfold upN; grind
    have e3 : 100000000 * (1000000 * cdivN (l * upN x σ) 1000000) = 100000000000000 * cdivN (l * upN x σ) 1000000 := by
      rw [← Nat.mul_assoc]
    rw [e1, ← e3]
    exact Nat.le_trans c (e2 ▸ Nat.mul_le_mul_left _ a)

theorem dustI_cast (w : Nat) : dustI (w : Int) = (dustMaxN w : Int) := by
  unfold dustI dustMaxN
  by_cases h : w = 0
  · subst h; simp
  · simp only [h, ite_false, show ¬ ((w : Int) ≤ 0) by omega]; omega

/-- **The runtime requirement is at least the exact one** (`stressReqN` rounds every piece up). -/
theorem req_sound (w l x σ im fee mm : Nat) :
    reqX σ im fee mm w l x ≤ 100000000000000 * (stressReqN w l x σ im mm fee : Int) := by
  unfold reqX stressReqN
  by_cases h : w = 0
  · subst h; simp
  · simp only [h, ite_false, show ¬ ((w : Int) ≤ 0) by omega, dustI_cast]
    unfold imMaxN; simp only [h, ite_false]
    have ca : (w : Int) * im * (10000 + σ) * x ≤ 100000000000000 * (mReqN w (pSigN x σ) im : Int) :=
      Int.ofNat_le.mpr (mReq_ge_x w x σ im)
    have cb : (w : Int) * fee * (10000 + σ) * x ≤ 100000000000000 * (mReqN w (pSigN x σ) fee : Int) :=
      Int.ofNat_le.mpr (mReq_ge_x w x σ fee)
    have cc : (l : Int) * σ * 10000 * x ≤ 100000000000000 * (lossN l x σ : Int) := Int.ofNat_le.mpr (loss_ge l x σ)
    have e : ((max (mReqN w (pSigN x σ) im + dustMaxN w) mm + mReqN w (pSigN x σ) fee + lossN l x σ : Nat) : Int) =
        max ((mReqN w (pSigN x σ) im : Int) + dustMaxN w) mm + mReqN w (pSigN x σ) fee + lossN l x σ := by omega
    rw [e]; omega

/-- The runtime exit charge (`rangeCharge`, Nat model: `mulDiv64` floors `x·σ`, `mulDiv64Ceil` rounds the rest up, the guarded
    subtractions are Nat truncation). -/
def chargeN (σ lo hi aL aS x : Nat) : Nat :=
  if lo = 0 then 0 else
    cdivN (aL * ((hi + upN hi σ) - (x + x * σ / 10000))) 1000000 + cdivN (aS * ((x - x * σ / 10000) - (lo - upN lo σ))) 1000000

theorem upN_le (p σ : Nat) (hσ : σ ≤ 10000) : upN p σ ≤ p := by
  unfold upN cdivN
  have : p * σ ≤ p * 10000 := Nat.mul_le_mul_left p hσ
  have := Nat.div_le_div_right (c := 10000) (show p * σ + 10000 - 1 ≤ p * 10000 + 9999 by omega)
  have e : (p * 10000 + 9999) / 10000 = p := by omega
  omega

/-- **The runtime charge is at least the exact one** (for `lo > 0`, `σ ≤ 100%`). -/
theorem charge_sound (σ lo hi aL aS x : Nat) (hσ : σ ≤ 10000) (hlo : 0 < lo) :
    chX σ lo hi aL aS x ≤ 100000000000000 * (chargeN σ lo hi aL aS x : Int) := by
  unfold chargeN; simp only [show lo ≠ 0 by omega, ite_false]
  have u1 : (hi : Int) * σ ≤ 10000 * (upN hi σ : Int) := Int.ofNat_le.mpr (le_mul_cdivN (hi * σ) 10000 (by decide))
  have u2 : (lo : Int) * σ ≤ 10000 * (upN lo σ : Int) := Int.ofNat_le.mpr (le_mul_cdivN (lo * σ) 10000 (by decide))
  have f1 : ((x * σ / 10000 : Nat) : Int) * 10000 ≤ (x : Int) * σ := Int.ofNat_le.mpr (Nat.div_mul_le_self (x * σ) 10000)
  have ul := upN_le lo σ hσ
  have xs : x * σ / 10000 ≤ x := by
    have : x * σ ≤ x * 10000 := Nat.mul_le_mul_left x hσ
    have := Nat.div_le_div_right (c := 10000) this
    rw [Nat.mul_div_cancel _ (by decide)] at this; exact this
  generalize hq : x * σ / 10000 = fl at f1 xs
  generalize hdL : (hi + upN hi σ) - (x + fl) = dL
  generalize hdS : (x - fl) - (lo - upN lo σ) = dS
  have kL : max 0 (((hi : Int) - x) * (10000 + σ)) ≤ 10000 * (dL : Int) := by
    have e : ((hi : Int) - x) * (10000 + σ) = 10000 * hi + hi * σ - (10000 * x + x * σ) := by grind
    have : (dL : Int) ≥ (hi : Int) + upN hi σ - (x + fl) := by omega
    omega
  have kS : max 0 (((x : Int) - lo) * (10000 - σ)) ≤ 10000 * (dS : Int) := by
    have e : ((x : Int) - lo) * (10000 - σ) = 10000 * x - x * σ - (10000 * lo - lo * σ) := by grind
    have : (dS : Int) ≥ (x : Int) - fl - (lo - upN lo σ) := by omega
    omega
  have cL : (aL : Int) * dL ≤ 1000000 * (cdivN (aL * dL) 1000000 : Int) := Int.ofNat_le.mpr (le_mul_cdivN (aL * dL) 1000000 (by decide))
  have cS : (aS : Int) * dS ≤ 1000000 * (cdivN (aS * dS) 1000000 : Int) := Int.ofNat_le.mpr (le_mul_cdivN (aS * dS) 1000000 (by decide))
  have mL := Int.mul_le_mul_of_nonneg_left kL (show (0 : Int) ≤ aL * 10000 by omega)
  have mS := Int.mul_le_mul_of_nonneg_left kS (show (0 : Int) ≤ aS * 10000 by omega)
  unfold chX
  have e1 : (aL : Int) * 10000 * (10000 * (dL : Int)) = 100000000 * ((aL : Int) * dL) := by grind
  have e2 : (aS : Int) * 10000 * (10000 * (dS : Int)) = 100000000 * ((aS : Int) * dS) := by grind
  have e3 : ((cdivN (aL * dL) 1000000 + cdivN (aS * dS) 1000000 : Nat) : Int) =
    (cdivN (aL * dL) 1000000 : Int) + (cdivN (aS * dS) 1000000 : Int) := by omega
  rw [e3]
  have e4 : (aL : Int) * 10000 * max 0 (((hi : Int) - x) * (10000 + σ)) = (aL : Int) * 10000 * max 0 (((hi : Int) - x) * (10000 + (σ : Int))) := rfl
  omega

/-- **Endpoint transfer.** If the runtime's check at a range end `y` passes (`stressReqN + chargeN ≤ eqAt`) and `eqAt` rounds against
    the LP (`1e14·eqAt ≤ eqX`, the premise `window_rewind` also uses), the exact lock holds at `y`. -/
theorem check_sound (σ im fee mm lo hi y eqAt : Nat) (E s p aL aS : Int) (hσ : σ ≤ 10000) (hlo : 0 < lo)
    (haL : 0 ≤ aL) (haS : 0 ≤ aS)
    (hchk : stressReqN (Anchor.wI s aL aS).toNat (Anchor.lstarI s aL aS).toNat y σ im mm fee + chargeN σ lo hi aL.toNat aS.toNat y ≤ eqAt)
    (heq : 100000000000000 * (eqAt : Int) ≤ eqX E s p y) :
    lockX σ im fee mm lo hi E s p aL aS y := by
  have hw : (0 : Int) ≤ Anchor.wI s aL aS := by unfold Anchor.wI Anchor.wLI; omega
  have hl : (0 : Int) ≤ Anchor.lstarI s aL aS := by unfold Anchor.lstarI Anchor.wLI; omega
  have r := req_sound (Anchor.wI s aL aS).toNat (Anchor.lstarI s aL aS).toNat y σ im fee mm
  have c := charge_sound σ lo hi aL.toNat aS.toNat y hσ hlo
  rw [Int.toNat_of_nonneg hw, Int.toNat_of_nonneg hl] at r
  rw [Int.toNat_of_nonneg haL, Int.toNat_of_nonneg haS] at c
  have : (stressReqN (Anchor.wI s aL aS).toNat (Anchor.lstarI s aL aS).toNat y σ im mm fee : Int) +
      (chargeN σ lo hi aL.toNat aS.toNat y : Int) ≤ eqAt := Int.ofNat_le.mpr hchk
  unfold lockX; omega

/-- Numbers (kernel-evaluated; client unit C3 / C4): on `[80, 100]` at σ 20%, 1 u long and 1 u short, the charge at 80 is 24 USDC (long
    exits up to 120 against the stressed 96) and at 100 it is 16 USDC (short exits down to 64 against the stressed 80). -/
theorem charge_numbers :
    chargeN 2000 80000000 100000000 1000000 1000000 80000000 = 24000000 ∧
    chargeN 2000 80000000 100000000 1000000 1000000 100000000 = 16000000 := by
  constructor <;> decide

end Range

end Companions.RiskController.CapitalV8
