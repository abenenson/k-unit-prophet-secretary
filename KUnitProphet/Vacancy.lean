module

public import KUnitProphet.Discount
public import KUnitProphet.Variance

/-!
# A common lower bound on the probability of spare capacity

The calibrated unfilled count has a second moment at most ten times
the square of its mean. A quadratic bound gives an explicit lower tail.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n k : ℕ}

/-- Spare slots as a function of the potential count. -/
def spare (k j : ℕ) := (k:ℝ) - ↑(min k j)

/-- The count leaves at least one sixth of a square root of capacity free. -/
def roomy (k j : ℕ) := bit (Real.sqrt k / 6 ≤ (k:ℝ) - j)

namespace Anchor

variable {I : Instance n} (A : Anchor I k)

/-- Expected spare slots. -/
def vacancyMean (k : ℕ) := (k:ℝ)*(1-gamma k)

theorem vacancyMean_lower (hk : 2 ≤ k) : Real.sqrt k/3 ≤ vacancyMean k := by
  have h := mul_le_mul_of_nonneg_right (gap_scaled hk) (Real.sqrt_nonneg k)
  rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  rw [vacancyMean]
  linarith only [h, Real.sqrt_nonneg k]

theorem spare_mean : countMean univ A.p (spare k) = vacancyMean k := by
  change countMean univ A.p (fun j ↦ (k:ℝ) - ↑(min k j)) = _
  rw [countMean_sub, countMean_const, ← capped, A.cap, vacancyMean]
  ring

theorem spare_second (hk : 2 ≤ k) :
    countMean univ A.p (fun j ↦ spare k j ^ 2) ≤ 10 * vacancyMean k ^ 2 := by
  have he (j : ℕ) : spare k j ^ 2 ≤ ((j : ℝ)-k)^2 := by
    unfold spare
    rcases le_total k j with h | h
    · rw [min_eq_left h, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [min_eq_right h, sub_sq_comm]
  have hp := fun i (_ : i ∈ univ) ↦ A.mem i
  refine (countMean_mono hp he).trans ((count_square hp (k:ℝ)).trans ?_)
  have ho := overflow_nn k hp
  rw [overflow, A.cap] at ho
  have hd : (k:ℝ) - ∑ i, A.p i ≤ vacancyMean k := by
    rw [vacancyMean]
    linarith only [ho]
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr A.mean_le) hd 2
  have ht := pow_le_pow_left₀ (by positivity) (vacancyMean_lower hk) 2
  rw [sub_sq_comm]
  linarith only [A.mean_le, hs, ht, Real.sq_sqrt (Nat.cast_nonneg k)]

theorem roomy_prob (hk : 2 ≤ k) : 1/40 ≤ countMean univ A.p (roomy k) := by
  let m := vacancyMean k
  have hl : Real.sqrt k/3 ≤ m := vacancyMean_lower hk
  have hx := sqrt_ge_one hk
  have hm : 0 < m := by linarith
  have h (j : ℕ) : (40*m)*(spare k j - m/2) ≤
      (spare k j)^2 + (400*m^2)*roomy k j := by
    unfold roomy
    by_cases he : Real.sqrt k / 6 ≤ (k:ℝ)-j
    · rw [bit_true he]
      linarith only [sq_nonneg (spare k j - 20*m), sq_nonneg m]
    · rw [bit_false he, mul_zero, add_zero]
      refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr ?_)) (sq_nonneg _)
      unfold spare
      rcases le_total k j with hj | hj
      · rw [min_eq_left hj]; linarith
      · rw [min_eq_right hj]; linarith
  have hu := countMean_mono (S := univ) (fun i _ ↦ A.mem i) h
  rw [countMean_mul, countMean_sub, countMean_const, A.spare_mean, countMean_add, countMean_mul] at hu
  apply (mul_le_mul_iff_right₀ (show 0 < m^2 by positivity)).mp
  unfold m at *
  linarith only [hu, A.spare_second hk]

theorem vacancy_prob (hk : 2 ≤ k) : 1/40 ≤ countMean univ A.p (vacancy k) := by
  refine (A.roomy_prob hk).trans (countMean_mono (fun i _ ↦ A.mem i) ?_)
  intro j
  unfold roomy vacancy
  split
  · exact bit_le_one _
  · rw [bit_false]
    have hj : (k:ℝ) ≤ j := by exact_mod_cast (by omega : k ≤ j)
    linarith [sqrt_ge_one hk]

end Anchor

end KUnitProphet
