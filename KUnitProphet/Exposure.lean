module

public import KUnitProphet.Moment
import Mathlib.Tactic.FieldSimp

/-!
# Static reach and the rank observable

Multiplying a scaled Bernoulli average by time gives an antiderivative
when the rank observable is the average of the first j+1 vacancies.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι]

private def flux (f : ℕ → ℝ) (j : ℕ) := (j+1 : ℝ) * f j - j * f (j-1)

/-- Linearity of the count law. -/
theorem countMean_add (S : Finset ι) (p : ι → ℝ) (f g : ℕ → ℝ) :
    countMean S p (fun j ↦ f j + g j) = countMean S p f + countMean S p g := by
  simp [countMean, mul_add, sum_add_distrib]

private theorem flux_diff (f : ℕ → ℝ) :
    (fun j ↦ flux f (j+1) - flux f j) =
    fun j ↦ (f (j+1) - f j) + flux (fun m ↦ f (m+1) - f m) j := by
  funext j
  cases j <;> simp [flux] <;> ring

private theorem flux_deriv (S : Finset ι) (p : ι → ℝ) (f : ℕ → ℝ) (z : ℝ) :
    HasDerivAt (fun x ↦ x * countMean S (fun i ↦ x * p i) f)
      (countMean S (fun i ↦ z * p i) (flux f)) z := by
  induction S using Finset.induction_on generalizing f with
  | empty => simpa [flux] using (hasDerivAt_id' z).mul_const (f 0)
  | @insert i S hi ih =>
    let g (j : ℕ) := f (j+1) - f j
    have e (x : ℝ) :
        x * countMean (insert i S) (fun j ↦ x * p j) f =
        x * countMean S (fun j ↦ x * p j) f +
        (x * p i) * (x * countMean S (fun j ↦ x * p j) g) := by
      rw [countMean_step _ hi]; unfold g; ring
    simp only [e]
    have hd := (ih f).add (((hasDerivAt_id' z).mul_const (p i)).mul (ih g))
    rw [countMean_step _ hi, flux_diff, countMean_add]
    convert hd using 1
    unfold g
    ring

private theorem rankPay_mul (k j : ℕ) :
    (j+1 : ℝ) * rankPay k j = min (k : ℝ) (j+1) := by
  rw [rankPay, mul_min_of_nonneg _ _ (by positivity), mul_one, mul_div_cancel₀ _ (by positivity),
    min_comm]

private theorem flux_rankPay (k : ℕ) : flux (rankPay k) = vacancy k := by
  funext j
  rw [flux, rankPay_mul]
  have he : (j : ℝ) * rankPay k (j-1) = min (k : ℝ) j := by
    cases j with
    | zero => simp
    | succ m => simpa using rankPay_mul k m
  rw [he, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_min, ← Nat.cast_min, vacancy]
  split
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    push_cast
    ring
  · rw [min_eq_left (by omega), min_eq_left (by omega), sub_self]

/-- Average vacancy for an extra tag in a single bucket is the static
rank observable, including at capacity zero and for deterministic trials. -/
theorem integral_vacancy (S : Finset ι) (p : ι → ℝ) (k : ℕ) :
    (∫ z in (0 : ℝ)..1, countMean S (fun i ↦ z * p i) (vacancy k)) = acceptance k S p := by
  have hc : Continuous (fun z : ℝ ↦ countMean S (fun i ↦ z * p i) (vacancy k)) := by
    simpa using continuous_affine S (fun _ ↦ 0) p (vacancy k)
  have hd (z : ℝ) (_ : z ∈ Set.uIcc (0 : ℝ) 1) := flux_deriv S p (rankPay k) z
  simp only [flux_rankPay] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable ..)]
  simp
  rfl

end KUnitProphet
