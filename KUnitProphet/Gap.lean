module

public import KUnitProphet.TwoConstants
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Size of the correlation gap

Compare the Stirling sequence at k to its value at 2. The resulting
lower bound on the gap also controls the acceptance margin at small k.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {k : ℕ}

private theorem gap_eq (hk : 0 < k) :
    (1-gamma k) * Real.sqrt k = 1 / (Real.sqrt 2 * Stirling.stirlingSeq k) := by
  have he : Real.exp (k : ℝ) = Real.exp 1 ^ k := by simp
  rw [gamma, sub_sub_cancel, Real.exp_neg, he, Stirling.stirlingSeq, Real.sqrt_mul (by norm_num),
    div_pow]
  field_simp

/-- The gap times the square root of capacity is at least 0.38. -/
theorem gap_scaled (hk : 2 ≤ k) : 38/100 ≤ (1-gamma k) * Real.sqrt k := by
  have h : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 2 := by
    obtain _ | k := k
    · omega
    exact Stirling.stirlingSeq'_antitone (show 1 ≤ k by omega)
  have hd : 0 < Stirling.stirlingSeq k := by
    have : 0 < k := by omega
    unfold Stirling.stirlingSeq
    positivity
  have ht : (141/100 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine le_trans (b := (1-gamma 2) * Real.sqrt 2) ?_ ?_
  · linarith only [mul_le_mul (show 27/100 ≤ 1-gamma 2 by linarith [Two.gamma_bounds.2])
      ht (by norm_num) (by linarith [Two.gamma_bounds.2])]
  · have h₂ := gap_eq (by decide : 0 < 2)
    norm_num only [Nat.cast_ofNat] at h₂
    rw [h₂, gap_eq (by omega : 0 < k)]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h (by positivity))

theorem sqrt_ge_one (hk : 2 ≤ k) : 1 ≤ Real.sqrt k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg k), Real.sqrt_nonneg k]

theorem gamma_half (hk : 2 ≤ k) : 1/2 ≤ gamma k := by
  have hl : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num
  have hm : Real.sqrt 2 ≤ Real.sqrt k := Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have hu : 1 ≤ Stirling.stirlingSeq k := by
    refine le_trans ?_ (Stirling.sqrt_pi_le_stirlingSeq (by omega : k ≠ 0))
    nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.pi_gt_three, Real.sqrt_nonneg Real.pi]
  have he : Real.sqrt 2 ≤ Real.sqrt 2 * Stirling.stirlingSeq k :=
    le_mul_of_one_le_right (by positivity) hu
  have hd := gap_eq (show 0 < k by omega)
  rw [eq_div_iff (by nlinarith : Real.sqrt 2 * Stirling.stirlingSeq k ≠ 0)] at hd
  have hx : 2 ≤ Real.sqrt k * (Real.sqrt 2 * Stirling.stirlingSeq k) := by
    simpa [← sq, Real.sq_sqrt] using mul_le_mul hm he (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith only [hd, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (gamma_lt_one (by omega : 0 < k)).le)]

theorem gain_factor_le_one (hk : 2 ≤ k) :
    gamma k + 1 / (2^52 * Real.sqrt k) ≤ 1 := by
  have h := sqrt_ge_one hk
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [gap_scaled hk]

/-- The high-only gate has a uniform acceptance margin below the reserve switch. -/
theorem short_margin (hk : 2 ≤ k) (hs : k < 576) :
    gamma k + 1/200 ≤ 1 - gamma k / (k+1) := by
  let x := Real.sqrt k
  have hx : (1 : ℝ) ≤ x := sqrt_ge_one hk
  have he : x^2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have hu : (k : ℝ) < 576 := by exact_mod_cast hs
  have hm : x * (1 + ((k : ℝ)+1)/200) ≤ 38/100 * ((k : ℝ)+2) := by
    rcases le_total x 4 with h | h
    · have h1 : x ≤ 355/1000*((k : ℝ)+2) := by
        linarith only [sq_nonneg (x - 141/100), he, hx, Nat.cast_nonneg (α := ℝ) k]
      linarith only [h1, mul_le_mul_of_nonneg_right h
        (show 0 ≤ (k : ℝ)+1 by positivity), Nat.cast_nonneg (α := ℝ) k]
    · have h1 : x ≤ 24 := by nlinarith
      have h2 : 4*x ≤ k := by nlinarith
      linarith only [h2, mul_le_mul_of_nonneg_right h1
        (show 0 ≤ (k : ℝ)+1 by positivity), Nat.cast_nonneg (α := ℝ) k]
  have hd : 0 < x * ((k : ℝ)+1) := by positivity
  apply (mul_le_mul_iff_right₀ hd).mp
  have hgap : 38/100 ≤ (1-gamma k)*x := gap_scaled hk
  have hb := mul_le_mul_of_nonneg_right hgap (show 0 ≤ (k : ℝ)+2 by positivity)
  rw [mul_sub, mul_assoc _ _ (gamma k / _), mul_div_cancel₀ _ (by positivity)]
  linarith only [hm, hb]

end KUnitProphet
