module

public import KUnitProphet.Counts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite Poisson comparison

The derivative of the capped mean is the lower tail. Its tangent line gives
the induction step for comparison with an arbitrary finite Bernoulli sum.
-/

public noncomputable section

namespace KUnitProphet

open Finset

namespace Poisson

private def a (k : ℕ) (x : ℝ) := x ^ k / k.factorial

private def poly (k : ℕ) (x : ℝ) := ∑ j ∈ range k, a j x

private theorem poly_succ (k : ℕ) (x : ℝ) : poly (k+1) x = poly k x + a k x :=
  sum_range_succ _ _

private theorem shift (k : ℕ) (x : ℝ) : (k + 1 : ℝ) * a (k+1) x = x * a k x := by
  unfold a
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

private theorem deriv_a (k : ℕ) (x : ℝ) : HasDerivAt (a (k+1)) (a k x) x := by
  have h := (hasDerivAt_pow (k+1) x).div_const (↑(k+1).factorial : ℝ)
  unfold a
  convert h using 1
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

private theorem deriv_poly (k : ℕ) (x : ℝ) :
    HasDerivAt (poly (k+1)) (poly k x) x := by
  induction k with
  | zero =>
    rw [show poly 1 = fun _ ↦ 1 from funext fun t ↦ by simp [poly, a]]
    simpa [poly] using (hasDerivAt_const x (1 : ℝ))
  | succ k ih =>
    rw [show poly (k+1+1) = fun t ↦ poly (k+1) t + a (k+1) t from funext (poly_succ _),
      poly_succ k x]
    exact ih.add (deriv_a k x)

/-- Probability of fewer than `k` occurrences, given by the finite exponential sum. -/
def lower (k : ℕ) (x : ℝ) := Real.exp (-x) * poly k x

private theorem deriv_lower (k : ℕ) (x : ℝ) :
    HasDerivAt (lower (k+1)) (-(Real.exp (-x) * a k x)) x := by
  have h := ((hasDerivAt_id' x).neg.exp).mul (deriv_poly k x)
  unfold lower
  convert h using 1
  rw [poly_succ]
  simp only [Pi.neg_apply]
  ring

/-- Finite sum for the lower tail, including the zero-capacity case. -/
theorem lower_sum (k : ℕ) (x : ℝ) :
    lower k x = Real.exp (-x) * ∑ j ∈ range k, x^j / j.factorial := by
  unfold lower poly a
  rfl

/-- The slope of the lower tail is the negative point mass at its boundary. -/
theorem lower_slope (k : ℕ) (x : ℝ) :
    HasDerivAt (lower (k+1)) (-(Real.exp (-x) * (x^k / k.factorial))) x :=
  deriv_lower k x

private theorem lower_step (k : ℕ) (x : ℝ) :
    lower (k+1) x = lower k x + Real.exp (-x) * a k x := by
  rw [lower, poly_succ, mul_add, lower]

private theorem formula (k : ℕ) (x : ℝ) :
    poissonCap k x = k - Real.exp (-x) * ((k - x) * poly k x + k * a k x) := by
  unfold poissonCap
  congr 2
  induction k with
  | zero => simp [poly]
  | succ k ih =>
    rw [sum_range_succ, poly_succ]
    push_cast
    rw [shift]
    have he : ∑ j ∈ range k, (k + 1 - (j : ℝ)) * x ^ j / j.factorial =
        (∑ j ∈ range k, (k - (j : ℝ)) * x ^ j / j.factorial) + poly k x := by
      unfold poly a
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [he, ih]
    unfold a
    ring

private theorem step (k : ℕ) (x : ℝ) :
    poissonCap (k+1) x = poissonCap k x + 1 - lower (k+1) x := by
  rw [formula, formula, lower, poly_succ]
  push_cast
  rw [shift]
  ring

/-- The derivative is the probability of still having a vacant slot. -/
theorem deriv_cap (k : ℕ) (x : ℝ) : HasDerivAt (poissonCap k) (lower k x) x := by
  induction k with
  | zero =>
    rw [show poissonCap 0 = fun _ ↦ 0 from funext fun t ↦ by simp [poissonCap]]
    simpa [lower, poly] using (hasDerivAt_const x (0 : ℝ))
  | succ k ih =>
    rw [show poissonCap (k+1) = fun t ↦ poissonCap k t + 1 - lower (k+1) t from
      funext (step _), lower_step, ← sub_neg_eq_add]
    exact (ih.add_const 1).sub (deriv_lower k x)

private theorem lower_pos {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : 0 < lower k x := by
  unfold lower poly a
  apply mul_pos (Real.exp_pos _)
  exact sum_pos' (fun i _ ↦ by positivity) ⟨0, mem_range.mpr hk, by simp⟩

private theorem lower_anti (k : ℕ) : AntitoneOn (lower (k+1)) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x _ ↦ (deriv_lower k x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (deriv_lower k x).hasDerivWithinAt) ?_
  intro x hx
  have hx' : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
  unfold a
  exact neg_nonpos.mpr (by positivity)

/-- Strict monotonicity of the finite formula for positive capacity. -/
theorem strict {k : ℕ} (hk : 0 < k) : StrictMonoOn (poissonCap k) (Set.Ici 0) := by
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (fun x _ ↦ (deriv_cap k x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (deriv_cap k x).hasDerivWithinAt)
    fun _ hx ↦ lower_pos hk (Set.mem_Ici.mp (interior_subset hx))

/-- Adding one trial of probability `p` corresponds to moving along the tangent. -/
theorem tangent (k : ℕ) {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    poissonCap (k+1) (x+p) ≤ (1-p)*poissonCap (k+1) x + p*(1+poissonCap k x) := by
  obtain rfl | hp := hp.eq_or_lt
  · simp
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (poissonCap (k+1)) (lower (k+1))
    (show x < x + p by linarith)
    (fun t _ ↦ (deriv_cap _ t).continuousAt.continuousWithinAt) (fun t _ ↦ deriv_cap _ t)
  rw [add_sub_cancel_left, eq_div_iff hp.ne'] at he
  have hh := lower_anti k hx (hx.trans hc.1.le) hc.1.le
  linarith only [he, mul_le_mul_of_nonneg_right hh hp.le, congrArg (· * p) (step k x)]

end Poisson

/-- The capped mean at capacity equals k times the correlation-gap factor, even at k = 0. -/
theorem poissonCap_self (k : ℕ) : poissonCap k k = (k : ℝ) * gamma k := by
  rw [Poisson.formula, gamma, Poisson.a]
  ring

end KUnitProphet
