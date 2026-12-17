module

public import KUnitProphet.Factorial

/-!
# Third factorial moments and the two-slot overflow

A square on the realized count gives the weighted triple estimate without
conditioning. Two successive moment bounds control the terms of degree four and five.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

/-- Expected loss of eligible count to the capacity constraint. -/
def overflow (k : ℕ) (S : Finset ι) (p : ι → ℝ) := (∑ i ∈ S, p i) - capped k S p

theorem overflow_eq (k : ℕ) (S : Finset ι) (p : ι → ℝ) :
    overflow k S p = countMean S p (fun j ↦ (j : ℝ) - ↑(min k j)) := by
  rw [countMean_sub, countMean_id]
  rfl

theorem overflow_nn (k : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ overflow k S p := by
  rw [overflow_eq]
  exact countMean_nn hp fun j ↦ sub_nonneg.mpr (Nat.cast_le.mpr (min_le_right _ _))

private theorem triple_upper (j : ℕ) :
    (j : ℝ) - ↑(min 2 j) ≤ (1 / 6 : ℝ) * j.descFactorial 3 := by
  rcases j with _ | _ | _ | j
  · norm_num
  · norm_num
  · norm_num
  rw [min_eq_left (by omega)]
  simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero]
  push_cast
  linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) j) 3, sq_nonneg (j : ℝ),
    Nat.cast_nonneg (α := ℝ) j]

theorem overflow_two_upper (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) :
    overflow 2 S p ≤ (∑ i ∈ S, p i)^3 / 6 := by
  rw [overflow_eq]
  refine (countMean_mono hp triple_upper).trans ?_
  rw [countMean_mul]
  change 1/6 * factorialMoment S p 3 ≤ _
  linarith only [fm_three_le hp]

private theorem triple_square (c : ℝ) (j : ℕ) :
    (2*c) * j.descFactorial 3 ≤
    c^2 * ((j : ℝ) - ↑(min 2 j)) + j.descFactorial 5 +
    6 * (j.descFactorial 4 : ℝ) + 6 * (j.descFactorial 3 : ℝ) := by
  rcases j with _ | _ | _ | _ | _ | j
  · norm_num
  · norm_num
  · norm_num
  · norm_num; nlinarith [sq_nonneg (c-6)]
  · norm_num; nlinarith [sq_nonneg (c-12)]
  rw [min_eq_left (by omega)]
  simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero]
  push_cast
  linarith only [mul_nonneg (show 0 ≤ (j : ℝ)+3 by positivity)
    (sq_nonneg (c - ((j : ℝ)+5)*(j+4)))]

/-- Compare triples with overflow. The fourth and fifth moments cost at most
six times the mean and the squared mean per expected ordered triple. -/
theorem triple_le_overflow (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∑ i ∈ S, p i ≤ 2) :
    factorialMoment S p 3 ≤ (6 + 8 * ∑ i ∈ S, p i) * overflow 2 S p := by
  let q := ∑ i ∈ S, p i
  have hq : 0 ≤ q := sum_nonneg fun i hi ↦ (hp i hi).1
  let c := 6 + 8*q
  have hc : 0 < c := by unfold c; positivity
  have h := countMean_mono hp (triple_square c)
  simp only [countMean_add, countMean_mul, ← overflow_eq] at h
  change (2*c) * factorialMoment S p 3 ≤ c^2 * overflow 2 S p + factorialMoment S p 5 +
    6 * factorialMoment S p 4 + 6 * factorialMoment S p 3 at h
  have h5 := (fm_step hp 4).trans (mul_le_mul_of_nonneg_right hm (fm_nn hp 4))
  apply (mul_le_mul_iff_right₀ hc).mp
  unfold c q at *
  linarith only [h, h5, fm_step hp 3]

/-- A lower bound allowing repeated-coordinate triples to be paid for by
the sum of squared probabilities. -/
theorem overflow_two_lower (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∑ i ∈ S, p i ≤ 2) (hl : 29 / 100 ≤ ∑ i ∈ S, p i) :
    (∑ i ∈ S, p i)^2 / 48 ≤ 7/10 * overflow 2 S p + (∑ i ∈ S, (p i)^2) / 16 := by
  have h := (fm_three hp).trans (triple_le_overflow hp hm)
  have he : 6 + 8 * ∑ i ∈ S, p i ≤ (7/10)*48 * ∑ i ∈ S, p i := by linarith
  apply (mul_le_mul_iff_right₀ (show 0 < ∑ i ∈ S, p i by linarith)).mp
  linarith only [h, mul_le_mul_of_nonneg_right he (overflow_nn 2 hp)]

end KUnitProphet
