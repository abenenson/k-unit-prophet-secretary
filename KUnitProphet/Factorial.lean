module

public import KUnitProphet.Exposure

/-!
# Falling factorial moments of a Bernoulli count

A recurrence for one more trial bounds each successive factorial moment
by the total intensity times the preceding moment.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

theorem countMean_mul (S : Finset ι) (p : ι → ℝ) (c : ℝ) (f : ℕ → ℝ) :
    countMean S p (fun j ↦ c * f j) = c * countMean S p f := by
  unfold countMean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Expected number of ordered r-tuples of distinct successes. -/
def factorialMoment (S : Finset ι) (p : ι → ℝ) (r : ℕ) :=
  countMean S p fun j ↦ j.descFactorial r

theorem fm_nn (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    0 ≤ factorialMoment S p r := countMean_nn hp fun _ ↦ by positivity

@[simp] theorem fm_zero (S : Finset ι) (p : ι → ℝ) : factorialMoment S p 0 = 1 := by
  simp [factorialMoment]

theorem fm_insert {i : ι} (hi : i ∉ S) (p : ι → ℝ) (r : ℕ) :
    factorialMoment (insert i S) p (r+1) =
    factorialMoment S p (r+1) + p i * ((r+1 : ℝ) * factorialMoment S p r) := by
  have e (j : ℕ) : ((j+1).descFactorial (r+1) : ℝ) - j.descFactorial (r+1) =
      (r+1 : ℝ) * j.descFactorial r := by
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    push_cast
    rcases le_or_gt r j with h | h
    · rw [Nat.cast_sub h]; ring
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  unfold factorialMoment
  rw [countMean_step _ hi]
  simp only [e, countMean_mul]

@[simp] theorem fm_one (S : Finset ι) (p : ι → ℝ) : factorialMoment S p 1 = ∑ i ∈ S, p i := by
  induction S using Finset.induction_on with
  | empty => simp [factorialMoment]
  | @insert i S hi ih =>
    rw [fm_insert hi _ 0, sum_insert hi, ih, fm_zero]
    simp [add_comm]

theorem countMean_id (S : Finset ι) (p : ι → ℝ) :
    countMean S p (fun j ↦ (j : ℝ)) = ∑ i ∈ S, p i := by
  simpa [factorialMoment] using fm_one S p

/-- Consecutive factorial moments, including when the lower one vanishes. -/
theorem fm_step (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    factorialMoment S p (r+1) ≤ (∑ i ∈ S, p i) * factorialMoment S p r := by
  induction S using Finset.induction_on generalizing r with
  | empty => simp [factorialMoment]
  | @insert i S hi ih =>
    have hs := fun j hj ↦ hp j (mem_insert_of_mem hj)
    have h := (hp i (mem_insert_self ..)).1
    cases r with
    | zero => simp
    | succ r =>
      rw [fm_insert hi, fm_insert hi, sum_insert hi]
      push_cast
      linarith only [ih hs (r+1),
        mul_le_mul_of_nonneg_left (ih hs r) (show 0 ≤ p i * (r+1 : ℝ) by positivity),
        show 0 ≤ p i ^ 2 * (r+1 : ℝ) * factorialMoment S p r from
          mul_nonneg (by positivity) (fm_nn hs r)]

theorem fm_two (S : Finset ι) (p : ι → ℝ) :
    factorialMoment S p 2 = (∑ i ∈ S, p i)^2 - ∑ i ∈ S, (p i)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [factorialMoment]
  | @insert i S hi ih =>
    rw [fm_insert hi _ 1, sum_insert hi, sum_insert hi, ih, fm_one]
    push_cast
    ring

theorem fm_three (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ S, p i)^3 - 3 * (∑ i ∈ S, p i) * ∑ i ∈ S, (p i)^2 ≤
      factorialMoment S p 3 := by
  induction S using Finset.induction_on with
  | empty => simp [factorialMoment]
  | @insert i S hi ih =>
    rw [fm_insert hi _ 2, fm_two, sum_insert hi, sum_insert hi]
    push_cast
    linarith only [ih (fun j hj ↦ hp j (mem_insert_of_mem hj)),
      pow_nonneg (hp i (mem_insert_self ..)).1 3]

theorem fm_two_le (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) :
    factorialMoment S p 2 ≤ (∑ i ∈ S, p i)^2 := by
  simpa [sq] using fm_step hp 1

theorem fm_three_le (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) :
    factorialMoment S p 3 ≤ (∑ i ∈ S, p i)^3 := by
  rw [pow_succ', sq]
  exact (fm_step hp 2).trans (mul_le_mul_of_nonneg_left (by simpa [sq] using fm_two_le hp)
    (sum_nonneg fun i hi ↦ (hp i hi).1))

end KUnitProphet
