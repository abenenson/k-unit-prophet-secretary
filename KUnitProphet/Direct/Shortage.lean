module

public import KUnitProphet.Direct.SizeBias

/-!
# From expected shortage to a chance of serving a filler

A second moment on the spare slots and Cauchy on the vacancy event
give a quantitative bound for any finite Bernoulli count.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

/-- The pass probability certified by a normalized shortage of a. -/
def phi (a : ℝ) := a - a^2/2

theorem vacancy_mem (K : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) :
    countMean S p (vacancy K) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨countMean_nn hp fun j ↦ bit_nn (j < K),
    (countMean_mono hp fun j ↦ bit_le_one (j < K)).trans_eq (countMean_const ..)⟩

theorem spare_step (K j : ℕ) : spare K (j+1) = spare K j - vacancy K j := by
  unfold spare vacancy
  split
  · next h => rw [min_eq_right h, min_eq_right h.le]; push_cast; ring
  · next h => rw [min_eq_left (by omega), min_eq_left (by omega), sub_zero]

theorem spare_square (K : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) :
    countMean S p (fun j ↦ spare K j ^ 2) ≤
      countMean S p (spare K)^2 + K * countMean S p (vacancy K) := by
  have he (j : ℕ) : spare K j ^ 2 = K * spare K j - j * spare K j := by
    unfold spare
    rcases le_total K j with h | h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right h]; ring
  have hl := weight_lower hp (spare K) fun j ↦ by
    rw [spare_step]; exact sub_le_self _ (bit_nn (j < K))
  simp only [spare_step, countMean_sub] at hl
  have h₁ : countMean S p (vacancy K) ≤ countMean S p (spare K) :=
    countMean_mono hp fun j ↦ by linarith only [spare_step K j, spare_nn K (j+1)]
  have h₂ : (K:ℝ) - ∑ i ∈ S, p i ≤ countMean S p (spare K) := by
    rw [spare_eq]
    exact sub_le_sub_left (sub_nonneg.mp (overflow_nn K hp)) _
  simp only [he, countMean_sub, countMean_mul]
  linarith only [hl, mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h₁),
    mul_nonneg (countMean_nn hp (spare_nn K)) (vacancy_mem K hp).1]

/-- For independent flags, a lower bound on expected spare slots at K
controls the probability of fewer than K successes. -/
theorem shortage_prob {K k : ℕ} (hk : 0 < k) (hK : K ≤ k)
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) {a : ℝ} (ha : 0 ≤ a)
    (hm : a * Real.sqrt k ≤ countMean S p (spare K)) :
    phi a ≤ countMean S p (vacancy K) := by
  let v := countMean S p (vacancy K)
  have hv : v ∈ Set.Icc (0:ℝ) 1 := vacancy_mem K hp
  have he (j : ℕ) : vacancy K j * spare K j = spare K j := by
    unfold vacancy spare
    split
    · simp
    · next h => rw [min_eq_left (by omega), sub_self, mul_zero]
  have hs (j : ℕ) : vacancy K j ^ 2 = vacancy K j := by unfold vacancy; split <;> norm_num
  have hc := (count_cauchy hp _ _ he hs).trans
    (mul_le_mul_of_nonneg_left (spare_square K hp) hv.1)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
    (sub_nonneg.mpr hv.2)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hq
  have h : (1-v)*a^2 ≤ v^2 := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < k by positivity)).mp
    have h' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hK) (sq_nonneg v)
    unfold v at *
    linarith only [hc, hq, h']
  have hv' := hv.1
  have h' : a ≤ v + a^2/2 := (sq_le_sq₀ ha (by positivity)).mp (by
    linarith only [h, sq_nonneg (a^2)])
  exact sub_le_iff_le_add.mpr h'

end KUnitProphet.Direct
