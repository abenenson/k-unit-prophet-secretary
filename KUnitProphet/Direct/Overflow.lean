module

public import KUnitProphet.Direct.Pass
public import KUnitProphet.CapMix
public import KUnitProphet.Discount

/-!
# Overflow and rank failure

For counts with mean at most capacity, a second moment of the excess
controls the probability of reaching capacity, including equality.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ} {k : ℕ}

/-- Number of successes above capacity. -/
def excess (k j : ℕ) := (j:ℝ) - ↑(min k j)

theorem excess_step (k j : ℕ) :
    excess k (j+1) = excess k j + (1-vacancy k j) := by
  unfold excess vacancy
  split
  · next h => rw [min_eq_right h, min_eq_right h.le]; ring
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    push_cast
    ring

theorem excess_square (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) (hm : ∑ i ∈ S, p i ≤ k) :
    countMean S p (fun j ↦ excess k j ^ 2) ≤ k * (1-countMean S p (vacancy k)) := by
  have he (j : ℕ) : excess k j ^ 2 = j * excess k j - k * excess k j := by
    unfold excess
    rcases le_total k j with h | h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right h]; ring
  have hu := weight_upper hp (excess k) fun j ↦ by
    rw [excess_step]; exact le_add_of_nonneg_right (sub_nonneg.mpr (bit_le_one (j < k)))
  have hn : 0 ≤ countMean S p (fun j ↦ excess k (j+1)) := countMean_nn hp
    fun _ ↦ sub_nonneg.mpr (Nat.cast_le.mpr (min_le_right _ _))
  have ht := hu.trans (mul_le_mul_of_nonneg_right hm hn)
  simp only [excess_step, countMean_add, countMean_sub, countMean_const] at ht
  simp only [he, countMean_sub, countMean_mul]
  linarith only [ht]

/-- The weak event Q ≥ k has probability at least expected excess over √k. -/
theorem overflow_prob (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) (hm : ∑ i ∈ S, p i ≤ k) :
    overflow k S p ≤ (1-countMean S p (vacancy k)) * Real.sqrt k := by
  let g j := 1-vacancy k j
  have he (j : ℕ) : g j * excess k j = excess k j := by
    unfold g vacancy excess
    split
    · next h => rw [min_eq_right h.le, sub_self (j:ℝ), mul_zero]
    · simp
  have hs (j : ℕ) : g j ^ 2 = g j := by unfold g vacancy; split <;> norm_num
  have hc := count_cauchy hp _ _ he hs
  unfold g at hc
  rw [countMean_sub, countMean_const] at hc
  have hn := sub_nonneg.mpr (vacancy_mem k hp).2
  have hu := hc.trans (mul_le_mul_of_nonneg_left (excess_square hp hm) hn)
  apply (sq_le_sq₀ (overflow_nn k hp) (mul_nonneg hn (Real.sqrt_nonneg k))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), overflow_eq]
  exact hu.trans_eq (by ring)

theorem rank_loss (k j : ℕ) :
    ((k:ℝ)+1)*(1-rankPay k j) ≤ excess k j + (1-vacancy k j) := by
  rcases lt_or_ge j k with h | h
  · rw [rankPay_one h, excess, min_eq_right h.le, vacancy, ite_eq_left h]
    simp
  have he : (k:ℝ) ≤ j := by exact_mod_cast h
  rw [rankPay, min_eq_right ((div_le_one (by positivity)).mpr (by linarith)),
    excess, min_eq_left h, vacancy, ite_eq_right h.not_gt]
  have hn : 0 ≤ 1 - (k:ℝ)/(j+1) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  refine (mul_le_mul_of_nonneg_right (add_le_add_left he 1) hn).trans_eq ?_
  rw [mul_sub, mul_div_cancel₀ _ (by positivity : (j:ℝ)+1 ≠ 0)]
  ring

theorem rank_control (k : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) :
    ((k:ℝ)+1)*(1-acceptance k S p) ≤ overflow k S p + (1-countMean S p (vacancy k)) := by
  have h := countMean_mono hp (rank_loss k)
  rw [countMean_mul, countMean_sub, countMean_const, countMean_add, countMean_sub,
    countMean_const] at h
  rw [overflow_eq]
  exact h

/-- Removing a subfamily of flags loses at least its mass times the
original vacancy probability, and at most its mass. -/
theorem cap_drop {n : ℕ} (k : ℕ) {S : Finset (Fin n)} {p q : Fin n → ℝ}
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i ∈ S, q i ∈ Set.Icc (0:ℝ) 1)
    (hle : ∀ i ∈ S, q i ≤ p i) :
    capped k S p - capped k S q ∈ Set.Icc
      ((∑ i ∈ S, (p i - q i)) * countMean S p (vacancy k)) (∑ i ∈ S, (p i - q i)) := by
  constructor
  · have ht := capped_tangent k hp hq (.inr hle)
    have he := sum_le_sum (s := S) fun i hi ↦
      mul_le_mul_of_nonpos_left (vacancy_erase k hp hi) (sub_nonpos.mpr (hle i hi))
    have hu := ht.trans he
    rw [← sum_mul, sum_sub_distrib] at hu
    rw [sum_sub_distrib]
    linarith only [hu]
  · have he := overflow_mono k hq hp hle
    rw [sum_sub_distrib]
    unfold overflow at he
    linarith only [he]

end KUnitProphet.Direct
