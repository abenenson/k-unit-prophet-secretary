module

public import KUnitProphet.Poisson
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Central Poisson masses and vacancy

Reflect the first k terms in the next k terms. A weighted square
on the first block bounds the central mass using the very same vacancy.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

open Real

variable {k : ℕ}

/-- Unnormalized Poisson weight at mean k. -/
def term (k j : ℕ) : ℝ := (k:ℝ)^j / j.factorial

theorem term_nn (k j : ℕ) : 0 ≤ term k j := by unfold term; positivity

theorem term_step (k j : ℕ) : ((j:ℝ)+1) * term k (j+1) = k * term k j := by
  unfold term
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

theorem reflect_term (k j : ℕ) (hj : j < k) : term k (k-1-j) ≤ term k (k+j) := by
  have hk : (0:ℝ) < k := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  induction j with
  | zero =>
    have h := term_step k (k-1)
    rw [Nat.sub_add_cancel (by omega), Nat.cast_sub hj, Nat.cast_one, sub_add_cancel] at h
    exact (mul_left_cancel₀ hk.ne' h.symm).le
  | succ j ih =>
    have hl := term_step k (k-1-(j+1))
    rw [show k-1-(j+1)+1 = k-1-j by omega, Nat.cast_sub (by omega : j+1 ≤ k-1),
      Nat.cast_sub (by omega : 1 ≤ k)] at hl
    have hu := term_step k (k+j)
    rw [Nat.add_assoc k j 1] at hu
    push_cast at hl hu
    have he : (j:ℝ)+1 ≤ k := by exact_mod_cast hj.le
    have ha := mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr he)
    have hb : (0:ℝ) < k+j+1 := by positivity
    apply le_of_mul_le_mul_left _ (mul_pos hb hk)
    linarith only [congrArg (fun t : ℝ ↦ (k+j+1:ℝ)*t) hl, mul_le_mul_of_nonneg_left ha hb.le,
      congrArg (fun t : ℝ ↦ (k:ℝ)*t) hu, mul_nonneg (sq_nonneg ((j:ℝ)+1)) (term_nn k (k+j))]

theorem lower_half (k : ℕ) : Poisson.lower k k ≤ 1/2 := by
  have he : (∑ j ∈ range (k+k), term k j) ≤ exp k := sum_le_exp_of_nonneg (by positivity) _
  have hd := sum_le_sum (s := range k) fun j hj ↦ reflect_term k j (mem_range.mp hj)
  rw [sum_range_reflect] at hd
  rw [sum_range_add] at he
  rw [Poisson.lower_sum, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  change (∑ j ∈ range k, term k j) ≤ _
  linarith only [he,hd]

/-- Shift the index on the left block, retaining the boundary term. -/
theorem weighted_shift (k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range k, (j:ℝ)*f j*term k j) + k*f k*term k k =
      ∑ j ∈ range k, k*f (j+1)*term k j := by
  rw [← sum_range_succ, sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_succ, mul_right_comm, term_step]
  ring

theorem central_weight (hk : 0 < k) :
    √k * term k k ≤ ∑ j ∈ range k, term k j := by
  let x := √(k:ℝ)
  let f (j : ℕ) := (k:ℝ)-j-2*x
  have he := weighted_shift k f
  have hx : x^2 = k := sq_sqrt (Nat.cast_nonneg k)
  have h (j : ℕ) :
      (0:ℝ) ≤ 2*k*term k j + k*f (j+1)*term k j - j*f j*term k j := by
    unfold f
    push_cast
    linarith only [mul_nonneg (sq_nonneg ((k:ℝ)-j-x)) (term_nn k j),
      congrArg (fun t ↦ t*term k j) hx]
  have hu := sum_nonneg (s := range k) fun j _ ↦ h j
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← he] at hu
  rw [show f k = -2*x by unfold f; ring] at hu
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*k by positivity)
  change 2*(k:ℝ)*(x*term k k) ≤ _
  linarith only [hu]

theorem scaled_le_lower (hk : 0 < k) :
    (1-gamma k) * √k ≤ Poisson.lower k k := by
  rw [gamma, sub_sub_cancel, Poisson.lower_sum]
  have he := mul_le_mul_of_nonneg_left (central_weight hk) (exp_pos (-(k:ℝ))).le
  unfold term at he
  exact (show _ = exp (-(k:ℝ)) * (√k * ((k:ℝ)^k / k.factorial)) by ring).le.trans he

end KUnitProphet.Direct
