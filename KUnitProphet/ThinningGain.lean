module

public import KUnitProphet.Variance
public import KUnitProphet.Discount

/-!
# Gain from deleting a cheap qualifying rival

An intermediate count with enough expected overflow has positive mass
above capacity and below one and a half times capacity. On that range,
deleting one rival improves the acceptance of a high tag.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ} {k : ℕ}

private theorem overflow_prob (hk : 576 ≤ k) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∑ i ∈ S, p i ≤ k) (ho : Real.sqrt k / 8 ≤ overflow k S p) :
    1/64 ≤ countMean S p (fun j ↦ bit (k < j)) := by
  let μ := ∑ i ∈ S, p i
  let x := Real.sqrt k
  have hx : x^2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have hn : 0 ≤ x := Real.sqrt_nonneg _
  have h (j : ℕ) : (16*x)*((j:ℝ)-↑(min k j)) ≤
      ((j:ℝ)-μ)^2 + (64*(k:ℝ)) * bit (k < j) := by
    by_cases e : k < j
    · rw [min_eq_left e.le, bit_true e]
      change μ ≤ k at hm
      linarith only [sq_nonneg (j - μ - 8*x), mul_le_mul_of_nonneg_left hm hn, hx]
    · rw [min_eq_right (le_of_not_gt e), bit_false e, sub_self, mul_zero, mul_zero, add_zero]
      exact sq_nonneg _
  have he := countMean_mono hp h
  rw [countMean_mul, ← overflow_eq, countMean_add, countMean_mul] at he
  have hv := variance hp
  change countMean S p (fun j ↦ ((j:ℝ)-μ)^2) ≤ _ at hv
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  apply (mul_le_mul_iff_right₀ hk').mp
  change x/8 ≤ overflow k S p at ho
  linarith only [he, hv, hm, hx, mul_le_mul_of_nonneg_left ho hn]

private theorem drop_large (hk : 576 ≤ k) (j : ℕ) :
    (2 / (5*(k:ℝ))) * (bit (k < j) - bit (3*(k:ℝ)/2 < j)) ≤ drop k j := by
  have hk' : (576 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  by_cases h : k < j
  · rw [bit_true h]
    by_cases hu : 3*(k:ℝ)/2 < j
    · rw [bit_true hu, sub_self, mul_zero]; exact drop_nn ..
    rw [bit_false hu, sub_zero, mul_one]
    have hl : (k:ℝ) ≤ j := by exact_mod_cast h.le
    have e : drop k j = (k:ℝ)/((j+1)*(j+2)) := by
      unfold drop rankPay
      push_cast
      rw [min_eq_right ((div_le_one (by positivity)).mpr (by linarith)),
        min_eq_right ((div_le_one (by positivity)).mpr (by linarith))]
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have hu' : (j:ℝ)+2 ≤ 31/20*(k:ℝ) := by linarith
    have hh : (j:ℝ)+1 ≤ 31/20*(k:ℝ) := by linarith
    linarith only [mul_le_mul hh hu' (by positivity) (by positivity), sq_nonneg (k:ℝ)]
  · rw [bit_false h]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (bit_nn _))) (drop_nn ..)

/-- A quantitative decrease of the rank observable in an intermediate
count. The mean and overflow conditions are for the untagged labels alone. -/
theorem thinning_gain (hk : 576 ≤ k) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∑ i ∈ S, p i ≤ k) (ho : Real.sqrt k / 8 ≤ overflow k S p) :
    1 / (320 * (k:ℝ)) ≤ countMean S p (drop k) := by
  have hk' : (576 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (0 : ℝ) < k := by linarith
  have hu : countMean S p (fun j ↦ bit (3*(k:ℝ)/2 < j)) ≤ 1/128 := by
    refine (count_tail hp (show (0 : ℝ) < k/2 by positivity)
      (fun j ↦ 3*(k:ℝ)/2 < j) ?_).trans ?_
    · intro j hj
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
  refine le_trans ?_ (countMean_mono hp (drop_large hk))
  rw [countMean_mul, countMean_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub (overflow_prob hk hp hm ho) hu)
    (by positivity))
  field_simp
  norm_num

end KUnitProphet
