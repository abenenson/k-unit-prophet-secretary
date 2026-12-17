module

public import KUnitProphet.Histogram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sign of the two-trial exchange

For a count with two trials removed, compare the marginal utilization and the
drop in acceptance before and after one extra success. The proof multiplies
and sums histogram inequalities directly, including across zero entries.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

/-- Indicator of having at least one free slot. -/
def vacancy (k j : ℕ) : ℝ := if j < k then 1 else 0

/-- Probability that a tagged eligible arrival fits among the first `k`. -/
def rankPay (k j : ℕ) := min 1 ((k : ℝ) / (j + 1))

/-- Loss of rank probability caused by one further eligible rival. -/
def drop (k j : ℕ) := rankPay k j - rankPay k (j+1)

theorem rankPay_one {k j : ℕ} (h : j < k) : rankPay k j = 1 := by
  apply min_eq_left
  rw [le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast h

theorem drop_nn (k j : ℕ) : 0 ≤ drop k j := by
  unfold drop rankPay
  exact sub_nonneg.mpr (min_le_min_left _
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; linarith)))

theorem drop_eq_zero {k j : ℕ} (h : j+1 < k) : drop k j = 0 := by
  rw [drop, rankPay_one h, rankPay_one (show j < k by omega), sub_self]

theorem countMean_nn (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    {f : ℕ → ℝ} (h : ∀ d, 0 ≤ f d) : 0 ≤ countMean S p f :=
  (countMean_const S p 0).symm.le.trans (countMean_mono hp h)

/-- The ratio comparison needed for exchange, in cross-multiplied form. -/
theorem slope (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    countMean S p (fun j ↦ vacancy k (j+1)) * countMean S p (drop k) ≤
      countMean S p (vacancy k) * countMean S p (fun j ↦ drop k (j+1)) := by
  have hn (j : ℕ) : 0 ≤ vacancy k j := by unfold vacancy; split <;> simp
  have hd := countMean_nn hp (f := fun j ↦ drop k (j+1)) fun _ ↦ drop_nn _ _
  by_cases hk : 1 < k
  swap
  · have he : (fun j ↦ vacancy k (j+1)) = fun _ ↦ 0 := by
      funext j
      exact ite_eq_right (by omega)
    rw [he, countMean_const, zero_mul]
    exact mul_nonneg (countMean_nn hp hn) hd
  let m := S.card + 1
  have hm : S.card < m := Nat.lt_succ_self _
  have he (f : ℕ → ℝ) : countMean S p f =
      (∑ j ∈ range m, hist S p (j+1) * f (j+1)) + hist S p 0 * f 0 := by
    rw [countMean_hist _ _ (Nat.lt_succ_of_lt hm), sum_range_succ']
  rw [he (drop k), drop_eq_zero hk, mul_zero, add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_trans (le_add_of_nonneg_right (mul_nonneg (hist_nn hp 0) (hn 0)))
      (he (vacancy k)).ge) hd)
  rw [countMean_hist _ _ hm, countMean_hist _ _ hm, sum_mul, sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  by_cases h : i ≤ j
  · have hle := mul_le_mul_of_nonneg_right (hist_shape hp i j h)
      (mul_nonneg (hn (i+1)) (drop_nn k (j+1)))
    linarith only [hle]
  by_cases hv : i+1 < k
  · rw [drop_eq_zero (show j+1+1 < k by omega)]
    simp
  · simp [vacancy, hv]

/-- Linearity of the finite count expectation under subtraction. -/
theorem countMean_sub (S : Finset ι) (p : ι → ℝ) (f g : ℕ → ℝ) :
    countMean S p (fun j ↦ f j - g j) = countMean S p f - countMean S p g := by
  simp [countMean, mul_sub, sum_sub_distrib]

variable {a b : ι}

private theorem pair (p : ι → ℝ) (ha : a ∉ S) (hb : b ∉ S) (hne : a ≠ b) (f : ℕ → ℝ) :
    countMean (insert a (insert b S)) p f =
      countMean S p f + (p a+p b-p a*p b) *
        (countMean S p (fun j ↦ f (j+1)) - countMean S p f) +
      p a*p b * (countMean S p (fun j ↦ f (j+2)) - countMean S p (fun j ↦ f (j+1))) := by
  rw [countMean_insert _ (show a ∉ insert b S by simp [ha, hne]), countMean_insert _ hb,
    countMean_insert _ hb]
  ring

/-- The pair coefficients of utilization are the two vacancy probabilities. -/
theorem capped_pair (p : ι → ℝ) (ha : a ∉ S) (hb : b ∉ S) (hne : a ≠ b) (k : ℕ) :
    capped k (insert a (insert b S)) p = capped k S p +
      (p a+p b-p a*p b) * countMean S p (vacancy k) +
      p a*p b * countMean S p (fun j ↦ vacancy k (j+1)) := by
  have h (j : ℕ) : (↑(min k (j+1)) : ℝ) - ↑(min k j) = vacancy k j := by
    unfold vacancy
    split
    · rename_i h
      rw [min_eq_right h, min_eq_right h.le]
      push_cast
      ring
    · rename_i h
      rw [min_eq_left (by omega), min_eq_left (by omega), sub_self]
  unfold capped
  rw [pair p ha hb hne, ← countMean_sub, ← countMean_sub]
  simp only [h]

/-- The pair coefficients of acceptance are the two expected rank losses. -/
theorem acceptance_pair (p : ι → ℝ) (ha : a ∉ S) (hb : b ∉ S) (hne : a ≠ b) (k : ℕ) :
    acceptance k (insert a (insert b S)) p = acceptance k S p -
      (p a+p b-p a*p b) * countMean S p (drop k) -
      p a*p b * countMean S p (fun j ↦ drop k (j+1)) := by
  change countMean _ _ (rankPay k) = countMean _ _ (rankPay k) - _ - _
  rw [pair p ha hb hne]
  unfold drop
  rw [countMean_sub, countMean_sub]
  ring

end KUnitProphet
