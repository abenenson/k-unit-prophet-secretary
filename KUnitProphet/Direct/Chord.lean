module

public import KUnitProphet.Direct.Scale
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Calibration just below the anchor

Choose a trial mean explicitly and use the one-sided calibration lemma.
This avoids constructing the inverse of the capped Poisson mean.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

open Real

variable {k : ℕ}

theorem mass_peak (hk : 0 < k) {y : ℝ} (hy : 0 ≤ y) :
    exp (-y) * (y^k / k.factorial) ≤ 1 - gamma k := by
  have he : y / k ≤ exp ((y-k)/k) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [sub_div, div_self (by positivity : (k:ℝ) ≠ 0), sub_add_cancel]
  have hh := pow_le_pow_left₀ (by positivity) he k
  rw [div_pow, ← exp_nat_mul, mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    div_le_iff₀ (by positivity)] at hh
  rw [gamma, sub_sub_cancel, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left hh (exp_pos (-y)).le).trans_eq ?_
  rw [← mul_assoc, ← exp_add, sub_eq_add_neg, neg_add_cancel_left]

theorem chord_tail (hk : 2 ≤ k) {y : ℝ} (hy : 0 ≤ y)
    (hu : y < k) (hd : (k:ℝ)-y ≤ 0.022 * √k) :
    Poisson.lower k y ≤ Poisson.lower k k + 0.016 := by
  obtain _ | j := k
  · omega
  have hj : 0 < j := by omega
  obtain ⟨u,ht,he⟩ := exists_hasDerivAt_eq_slope (Poisson.lower (j+1))
    (fun u ↦ -(exp (-u) * (u^j / j.factorial))) hu
    (fun t _ ↦ (Poisson.lower_slope _ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ Poisson.lower_slope _ t)
  rw [eq_div_iff (sub_pos.mpr hu).ne'] at he
  have hs : 0.022 * √(↑(j+1):ℝ) ≤ 0.032 * √j := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    push_cast
    linarith only [show (1:ℝ) ≤ j by exact_mod_cast hj]
  have hg := (scaled_le_lower hj).trans (lower_half j)
  have hm := mul_le_mul (mass_peak hj (hy.trans ht.1.le))
    (hd.trans hs) (sub_pos.mpr hu).le (sub_nonneg.mpr (gamma_lt_one hj).le)
  linarith only [hm,hg,he]

theorem chord (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.008*√k) :
    let y := (k:ℝ) - 1.7*d/gamma k
    0 < y ∧ (k:ℝ)*gamma k - d ≤ poissonCap k y := by
  have hg := gamma_bound hk
  have hp : 0 < gamma k := by linarith
  have hx := sqrt_ge_one hk
  let y := (k:ℝ) - 1.7*d/gamma k
  have hy : (k:ℝ) - y ≤ 0.022*√k := by
    unfold y
    rw [sub_sub_cancel, div_le_iff₀ hp]
    linarith only [hu,mul_le_mul_of_nonneg_right hg (sqrt_nonneg k),hx]
  have hy' : 0 < y := by nlinarith [sq_sqrt (Nat.cast_nonneg k)]
  refine ⟨hy', ?_⟩
  rcases hd.eq_or_lt with h | h
  · simp [← h, poissonCap_self]
  have hl : y < k := sub_lt_self _ (by positivity)
  obtain ⟨u,ht,he⟩ := exists_hasDerivAt_eq_slope (poissonCap k) (Poisson.lower k) hl
    (fun t _ ↦ (Poisson.deriv_cap _ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ Poisson.deriv_cap _ t)
  rw [poissonCap_self, eq_div_iff (sub_pos.mpr hl).ne'] at he
  have hh := chord_tail hk (hy'.le.trans ht.1.le) ht.2 (by linarith [ht.1])
  have hs : ((k:ℝ)-y)*gamma k = 1.7*d := by
    unfold y
    rw [sub_sub_cancel, div_mul_cancel₀ _ hp.ne']
  change _ ≤ poissonCap k y
  linarith only [he, hs, mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1.7)).trans (scalar hk))
      (sub_pos.mpr hl).le]

/-- A small utilization drop buys rank acceptance. The explicitly chosen
mean need only dominate the capped count, by one-sided calibration. -/
theorem acceptance_gain {ι : Type} [DecidableEq ι] {S : Finset ι} {q : ι → ℝ}
    (hk : 2 ≤ k) (hq : ∀ i ∈ S, q i ∈ Set.Icc (0:ℝ) 1)
    {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.008*√k)
    (he : capped k S q = k*gamma k-d) :
    gamma k + 0.7*d/k ≤ acceptance k S q := by
  have hk' : 0 < k := by omega
  let y := (k:ℝ) - 1.7*d/gamma k
  obtain ⟨hy,hc⟩ := chord hk hd hu
  have h := (calibration S q k y hk' hq hy.le (he.le.trans hc)).2
  have hp := gamma_pos hk'
  have hl : y ≤ k := sub_le_self _ (by positivity)
  have hu' : y*gamma k = k*gamma k - 1.7*d := by
    unfold y
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  have hx : y*(0.7*d/k) ≤ 0.7*d :=
    (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 0.7*d/k)).trans_eq
      (mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0))
  apply le_of_mul_le_mul_left _ (show 0 < y from hy)
  linarith only [h,he,hu',hx]

end KUnitProphet.Direct
