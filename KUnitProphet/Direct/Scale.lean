module

public import KUnitProphet.Direct.Central
public import KUnitProphet.Direct.Pass
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

/-!
# Elementary bounds on the correlation gap

Compare neighboring central masses directly using exponential inequalities.
All remaining scalar checks use rational enclosures.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

open Real

variable {k : ℕ}

theorem gap_formula (k : ℕ) :
    1-gamma k = (k:ℝ)^k / ((exp 1)^k * k.factorial) := by
  have h : exp (k:ℝ) = (exp 1)^k := by simp
  rw [gamma, sub_sub_cancel, exp_neg, h]
  ring

theorem gap_step (hk : 0 < k) :
    1-gamma (k+1) = (1-gamma k) * ((((k:ℝ)+1)/k)^k / exp 1) := by
  rw [gap_formula, gap_formula, Nat.factorial_succ, div_pow, pow_succ, pow_succ]
  push_cast
  field_simp

theorem gamma_mono {m : ℕ} (hm : 0 < m) (h : m ≤ k) : gamma m ≤ gamma k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    have hk := hm.trans_le h
    have he : (((k:ℝ)+1)/k)^k ≤ exp 1 := by
      have hx : ((k:ℝ)+1)/k ≤ exp (1/k) := by
        rw [add_div, div_self (by positivity : (k:ℝ) ≠ 0), add_comm]
        exact add_one_le_exp _
      refine (pow_le_pow_left₀ (by positivity) hx k).trans_eq ?_
      rw [← exp_nat_mul, mul_one_div_cancel (by positivity : (k:ℝ) ≠ 0)]
    have hu := mul_le_of_le_one_right (sub_nonneg.mpr (gamma_lt_one hk).le)
      ((div_le_one (exp_pos _)).mpr he)
    linarith only [ih,hu,gap_step hk]

theorem tilt_ratio (hk : 0 < k) :
    exp 1 ^ 2 ≤ (((k:ℝ)+1)/k)^(2*k+1) := by
  let t : ℝ := 2/(2*k+1)
  have ht : t < 2 := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    linarith only [show (0:ℝ) < k by positivity]
  have he : exp t ≤ ((k:ℝ)+1)/k := by
    refine (exp_le_two_add_div_two_sub (by unfold t; positivity) ht).trans_eq ?_
    unfold t
    field_simp
    ring
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le he (2*k+1))
  rw [← exp_nat_mul, ← exp_nat_mul]
  push_cast
  unfold t
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*k+1 ≠ 0), mul_one]

theorem eta_step (hk : 0 < k) : eta k ≤ eta (k+1) := by
  let d := ((k:ℝ)+1)/k
  have hd : 0 ≤ d := by unfold d; positivity
  have h : 1 ≤ d^k / exp 1 * √d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (exp_pos _), one_mul]
    refine (sq_le_sq₀ (exp_pos _).le (by positivity)).mp ?_
    rw [mul_pow, sq_sqrt hd, ← pow_mul, mul_comm k 2, ← pow_succ]
    exact tilt_ratio hk
  have hr : √(↑(k+1):ℝ) = √k * √d := by
    rw [← sqrt_mul (by positivity), Nat.cast_add, Nat.cast_one]
    unfold d
    rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  have he : eta (k+1) = eta k * (d^k / exp 1 * √d) := by
    rw [eta, gap_step hk, hr, eta]
    unfold d
    ring
  rw [he]
  exact le_mul_of_one_le_right
    (mul_nonneg (sub_nonneg.mpr (gamma_lt_one hk).le) (sqrt_nonneg _)) h

theorem eta_mono {m : ℕ} (hm : 0 < m) (h : m ≤ k) : eta m ≤ eta k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact ih.trans (eta_step (hm.trans_le h))

theorem gap_lower (k : ℕ) :
    (k:ℝ)^k / (2.719^k * k.factorial) ≤ 1-gamma k := by
  rw [gap_formula]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) k) (by positivity))

theorem gap_upper (k : ℕ) :
    1-gamma k ≤ (k:ℝ)^k / (2.718^k * k.factorial) := by
  rw [gap_formula]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) k) (by positivity))

theorem gamma_bound (hk : 2 ≤ k) : 0.72 ≤ gamma k := by
  refine le_trans ?_ (gamma_mono (by decide) hk)
  have he := gap_upper 2
  norm_num [Nat.factorial] at he
  linarith only [he]

theorem eta_bound (hk : 2 ≤ k) : 0.38 ≤ eta k := by
  refine le_trans ?_ (eta_mono (by decide) hk)
  have hx : 1.41 ≤ √(↑(2:ℕ):ℝ) := le_sqrt_of_sq_le (by norm_num)
  refine le_trans ?_ (mul_le_mul (gap_lower 2) hx (by norm_num)
    (sub_nonneg.mpr (gamma_lt_one (by decide)).le))
  norm_num [Nat.factorial]

theorem eta_large (hk : 16 ≤ k) : 0.395 ≤ eta k := by
  refine le_trans ?_ (eta_mono (by decide) hk)
  have hx : 4 ≤ √(↑(16:ℕ):ℝ) := le_sqrt_of_sq_le (by norm_num)
  refine le_trans ?_ (mul_le_mul (gap_lower 16) hx (by norm_num)
    (sub_nonneg.mpr (gamma_lt_one (by decide)).le))
  norm_num [Nat.factorial]

theorem lower_numeric (k : ℕ) :
    Poisson.lower k k ≤ (∑ j ∈ range k, (k:ℝ)^j / j.factorial) / 2.718^k := by
  rw [Poisson.lower_sum, exp_neg, ← div_eq_inv_mul, show exp (k:ℝ) = exp 1 ^ k by simp]
  exact div_le_div_of_nonneg_left (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) k)

/-- Room to move down from the anchor while preserving the price gain. -/
theorem scalar (hk : 2 ≤ k) : 1.7 * (Poisson.lower k k + 0.016) ≤ gamma k := by
  by_cases h : 11 ≤ k
  · have hu := gap_upper 11
    norm_num [Nat.factorial] at hu
    linarith only [gamma_mono (by decide) h, hu, lower_half k]
  have he := lower_numeric k
  have hu := gap_upper k
  interval_cases k <;> norm_num [sum_range_succ, Nat.factorial] at hu he <;>
    linarith only [hu,he]

end KUnitProphet.Direct
