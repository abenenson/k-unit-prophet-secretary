module

public import KUnitProphet.Static
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar estimates for the two-slot theorem

The upper tier has mass at most 0.29. The early duration increases
linearly with this mass. All decimal constants are rational.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

namespace Two

/-- Per-slot target utilization of the delayed gate. -/
def b : ℝ := 74895/100000

/-- Target total probability of the high tier. -/
def tier : ℝ := 29/100

/-- Early fraction when the attained tier mass is x. -/
def time (x : ℝ) := 1/8 + 2/25*x

/-- Maximum cost of each unit of static slack. -/
def cost : ℝ := 618/100

/-- Credited floor at half the expected number of high labels, scaled by time. -/
def credit (x : ℝ) := 47/100 * time x * x

/-- Lower bound on conditional late reach. -/
def late (x : ℝ) := 2*b/(21/10) - (time x*x)/6 - (time x*x)^2/3

/-- Lower bound on conditional early reach. -/
def early (x : ℝ) := 1 - (time x*x)^2/6

theorem gamma_bounds : 729329/1000000 ≤ gamma 2 ∧ gamma 2 ≤ 73/100 := by
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add, sq]
  have hl : (27182818/10000000 : ℝ)^2 < Real.exp 2 := by
    rw [h]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
  have hu : Real.exp 2 < (2719/1000 : ℝ)^2 := by
    rw [h]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le (by decide)
  have he : gamma 2 = 1 - 2 / Real.exp 2 := by
    norm_num [gamma, Nat.factorial, Real.exp_neg]
    ring
  rw [he]
  constructor <;> field_simp <;> linarith

theorem poisson_upper_point : 2*b ≤ poissonCap 2 (21/10) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 21/10 by norm_num) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  norm_num [poissonCap, sum_range_succ, Nat.factorial, Real.exp_neg, b]
  field_simp
  linarith

variable {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) tier)

include hx

theorem time_bounds : 1/8 ≤ time x ∧ time x ≤ 741/5000 := by
  unfold time
  rcases hx with ⟨hl, hu⟩
  unfold tier at hu
  constructor <;> linarith

theorem early_late : 0 ≤ early x ∧ early x ≤ 1 ∧ 0 ≤ late x := by
  obtain ⟨hl, hu⟩ := time_bounds hx
  have hd := mul_le_mul hu hx.2 hx.1 (by norm_num)
  unfold tier at hd
  have hn : 0 ≤ time x*x := mul_nonneg (by linarith) hx.1
  unfold early late b
  have he := pow_le_pow_left₀ hn hd 2
  exact ⟨by linarith, by nlinarith [sq_nonneg (time x*x)], by linarith⟩

theorem combined_reach : b ≤ time x * early x + (1-time x) * late x := by
  obtain ⟨hl, hu⟩ := time_bounds hx
  have hh : time x * (1-time x) ≤ 741/5000 * (1-741/5000) := by
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hh hx.1
  have hd := mul_le_mul hu hx.2 hx.1 (by norm_num)
  have hn : 0 ≤ time x*x := mul_nonneg (by linarith) hx.1
  have he := mul_le_mul hd (mul_le_mul_of_nonneg_right hu hx.1) hn
    (by unfold tier; norm_num)
  have hp := mul_nonneg (show 0 ≤ time x by linarith) (sq_nonneg (time x*x))
  have hx' := hx.2
  unfold tier at he hx'
  unfold b early late
  unfold b time at *
  linarith only [hm, he, hp, hx']

theorem floor_cost :
    b * (b - credit x) ≤ cost * gamma 2 * (1 - time x - b + credit x) := by
  have he : 0 ≤ 1 - time x - b + credit x := by
    obtain ⟨hl, hu⟩ := time_bounds hx
    unfold b credit
    linarith only [hu, mul_nonneg (show 0 ≤ time x by linarith) hx.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left gamma_bounds.1 (show 0 ≤ cost by norm_num [cost])) he)
  unfold b credit time cost
  linarith only [sq_nonneg (x - 14/100), sq_nonneg x, hx.1]

omit hx in
theorem premium_cost : time tier ≤ cost * (4*tier/48) := by norm_num [time, tier, cost]

omit hx in
theorem margin : (1+cost) * (73206/100000) ≤ b + cost * gamma 2 := by
  unfold cost b
  linarith [gamma_bounds.1]

end Two

end KUnitProphet
