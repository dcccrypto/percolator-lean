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


/-! ## Option B (PROD-044, v8h): the LP's principal does not leave while holder records are open

`window_path` takes `hbook` (the LP's settled equity fell by no more than the model's settle loss plus the buyer fees since the lock) as
a hypothesis. Before v8h the runtime did not ensure the part of `hbook` that says "the LP withdrew nothing": every landed LpWithdraw
was itself a new lock, so a chain of withdrawals walked the anchor down and the window moved with it (council lean-ltv-r6 A2). In
v8h `lpWdUnlocked` (RiskController.lean) refuses an LP withdrawal while `rcLong + rcShort > 0` on an ACTIVE market. `LpLock` models the
LP's settled equity as a ledger of events between two points in time and `window_path_B` discharges that part of `hbook` by the
guard, for the lock of an anchor A1 at which `es` (the events since it) contains no open, uncovered fill or Drain hand-off that landed after A1: a later
one of those is a new lock the theorem does not cover (pre-review F2). The ledger is about WITHDRAWALS; the other outflows are the settle loss and the
buyer fees (`hdrift`, `hfee`), and `dialsOk_spread_fee` (spread >= 2 * tradeFeeBps) is the dial rule that keeps those fees from exceeding what the exec
spread pays the LP back (pre-review F1; TESTED, rows OBF).

What is proved: the guard's three lemmas (RiskController.lean `lpWdUnlocked_*`), `LpLock.run_ge` (a ledger in which every withdrawal
sits in a locked state loses at most its drift and fees) and `window_path_B` (their composition with `window_path`). What is NOT proved:
that `handleLpWithdraw` / `handleSetDials` call the guard at the src 0 withdrawal site and the σ-lowering site (TESTED: rows OB*; mutants Rc8hNoLock, Rc8hNoSigma, Rc8hRxLocked killed by OBA1 / OBD1 / OBS1, the guard-definition mutants Rc8hAnyStatus / Rc8hLongOnly / Rc8hShortOnly / Rc8hAnd killed in the kernel), that the
cfg aggregates `rcLong` / `rcShort` equal the sum of the open records (an RC invariant from v3 on; stale records wait for SyncRec),
and the ledger-to-chain step `hE` (the real settled equity is at least the ledger; false by the rounding atoms of `window_path`'s own
`hbook` note). -/
namespace LpLock

/-- One event on the LP's settled equity. Amounts of `drift` and `gain` are in atoms × 1e6 (as `Path.PS.loss`), `fee` and `a` in atoms. -/
inductive Ev where
  | drift (d : Nat)
  | fee (f : Nat)
  | gain (g : Nat)
  | wd (a : Nat) (rcLong rcShort : UInt64) (st : UInt8)

/-- Equity (atoms × 1e6) after an event. A withdrawal lands only where the runtime guard `lpWdUnlocked` admits it. -/
def step (E : Int) : Ev → Int
  | .drift d => E - d
  | .fee f => E - 1000000 * f
  | .gain g => E + g
  | .wd a l s st => if lpWdUnlocked l s st then E - 1000000 * a else E

def run (E : Int) (es : List Ev) : Int := es.foldl step E

def driftSum : List Ev → Nat
  | [] => 0
  | .drift d :: es => d + driftSum es
  | _ :: es => driftSum es

def feeSum : List Ev → Nat
  | [] => 0
  | .fee f :: es => f + feeSum es
  | _ :: es => feeSum es

/-- Every withdrawal of the list is attempted with records open on an ACTIVE market (the guard refuses it). -/
def lockedWd : List Ev → Prop
  | [] => True
  | .wd _ l s st :: es => lpWdUnlocked l s st = false ∧ lockedWd es
  | _ :: es => lockedWd es

/-- A refused withdrawal moves nothing. -/
theorem step_wd_refused (E : Int) (a : Nat) (l s : UInt64) (st : UInt8) (h : lpWdUnlocked l s st = false) :
    step E (.wd a l s st) = E := by
  simp [step, h]

theorem run_ge : ∀ (es : List Ev) (E : Int), lockedWd es → E - driftSum es - 1000000 * feeSum es ≤ run E es
  | [], E, _ => by simp [run, driftSum, feeSum]
  | e :: es, E, h => by
    have ih := run_ge es (step E e)
    cases e with
    | drift d =>
      have := ih (by simpa [lockedWd] using h)
      simp only [run, List.foldl_cons, step, driftSum, feeSum] at this ⊢
      omega
    | fee f =>
      have := ih (by simpa [lockedWd] using h)
      simp only [run, List.foldl_cons, step, driftSum, feeSum] at this ⊢
      omega
    | gain g =>
      have := ih (by simpa [lockedWd] using h)
      simp only [run, List.foldl_cons, step, driftSum, feeSum] at this ⊢
      omega
    | wd a l s st =>
      have hl : lpWdUnlocked l s st = false := by simpa [lockedWd] using h.1
      have := ih (by simpa [lockedWd] using h.2)
      rw [step_wd_refused E a l s st hl] at this
      simp only [run, List.foldl_cons, driftSum, feeSum] at this ⊢
      rw [step_wd_refused E a l s st hl]
      omega

/-- A run of locked withdrawals alone leaves the equity untouched: the anchor cannot be walked down by withdrawing. -/
theorem no_walk (E : Int) (es : List Ev) (h : lockedWd es) (hw : ∀ e ∈ es, ∃ a l s st, e = .wd a l s st) : E ≤ run E es := by
  have := run_ge es E h
  have hd : driftSum es = 0 := by
    clear this h
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨a, l, s, st, rfl⟩ := hw e (by simp)
      simpa [driftSum] using ih (fun e he => hw e (by simp [he]))
  have hf : feeSum es = 0 := by
    clear this h hd
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨a, l, s, st, rfl⟩ := hw e (by simp)
      simpa [feeSum] using ih (fun e he => hw e (by simp [he]))
  rw [hd, hf] at this
  simpa using this

end LpLock

/-- **`window_path_B`: A2 (holder safety, inside the risk window) under option B.** `window_path` with `hbook` replaced by its
    accounting: `les` is the ledger of the LP's equity since the lock (settle drift, fees, gains, attempted withdrawals), `hdrift` /
    `hfee` tie its drift and fees to the path's loss and `feesPrev`, and `hE` says the real settled equity is at least the ledger.
    `hlocked` is the guard: every withdrawal attempted since the lock was made with records open on an ACTIVE market, so none landed
    (`LpLock.run_ge`). The lock (p0, E0, s0) is an anchor taken while the records were open, with no open, uncovered fill
    or Drain hand-off landed after it (those are later anchors; `es` has no event for them, so the hypotheses at A1 are the caller's to show). Nothing
    left the LP BY WITHDRAWAL in between. Docs: docs/risk-spec-2.11.md "The LP lock while records are open (v8h)". -/
theorem window_path_B (w l post q p0 p1 σ im minMm fee oi raw E0 E1 feesPrev : Nat) (s0 aL aS wL wS : Int) (es : List Path.Ev)
    (les : List LpLock.Ev)
    (hlock : stressReqN w l p0 σ im minMm fee ≤ E0)
    (hb : Path.inBand p0 (upN p0 σ) (Path.lock s0 p0) es)
    (hUa : (Path.run (Path.lock s0 p0) es).U ≤ aL)
    (hDa : (Path.run (Path.lock s0 p0) es).D ≤ aS)
    (hwL : s0 + aL ≤ wL) (hwS : aS - s0 ≤ wS) (hl : max (wL + aL) (wS + aS) ≤ l)
    (hlocked : LpLock.lockedWd les)
    (hdrift : (LpLock.driftSum les : Int) ≤ (Path.run (Path.lock s0 p0) es).loss)
    (hfee : LpLock.feeSum les ≤ feesPrev)
    (hE : LpLock.run (1000000 * (E0 : Int)) les ≤ 1000000 * (E1 : Int))
    (hfees : feesPrev + mReqN q p1 fee ≤ mReqN w (pSigN p0 σ) fee)
    (hp : p1 ≤ pSigN p0 σ) (hpost : post ≤ w) :
    handReqN post q oi raw p1 im minMm fee ≤ E1 := by
  have hge := LpLock.run_ge les (1000000 * (E0 : Int)) hlocked
  have hf : (1000000 : Int) * (LpLock.feeSum les : Int) ≤ 1000000 * (feesPrev : Int) := by
    have : (LpLock.feeSum les : Int) ≤ (feesPrev : Int) := Int.ofNat_le.mpr hfee
    omega
  exact window_path w l post q p0 p1 σ im minMm fee oi raw E0 E1 feesPrev s0 aL aS wL wS es hlock hb hUa hDa hwL hwS hl
    (by omega) hfees hp hpost


/-- **Non-vacuity of `window_path_B` at the FUND edge.** The same book and path as `fund_edge_instance`; the LP attempts a withdrawal of
    1,000 USDC with holder records open (4 u short) on an ACTIVE market (status 0): the guard refuses it, the ledger is the 5,920
    USDC settle loss alone, and alice's hand-off at mark 110 is covered. -/
theorem fund_edge_instance_B :
    handReqN 298000000 2000000 0 0 110000000 500 1000000 10 ≤ 1996000150 :=
  window_path_B 300000000 304000000 298000000 2000000 100000000 110000000 2000 500 1000000 10 0 0 7916000150 1996000150 0
    (-296000000) 0 4000000 0 300000000 [.px 110000000, .fund 10000000]
    [.wd 1000000000 0 4000000 0, .drift 5920000000000000]
    (by decide) (by simp only [Path.inBand]; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [LpLock.lockedWd]; decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Numbers (kernel-evaluated): the test market (mark 100 USDC = 1e8 atoms, im 500, fee 10, minMm 1 USDC) -/

/-- At σ = 2000 the lock on W = 1000 units (1e9 effective atoms; notional 100,000 USDC) is 26,120.0005 USDC (26120000500 atoms), i.e. 26.12%
    of notional (3.83×), and the stressed mark is 120 USDC. -/
theorem lock_numbers :
    pSigN 100000000 2000 = 120000000 ∧ stressReqN 1000000000 1000000000 100000000 2000 500 1000000 10 = 26120000500 := by
  constructor <;> decide

end Companions.RiskController.CapitalV8
