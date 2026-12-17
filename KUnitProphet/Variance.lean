module

public import KUnitProphet.Factorial

/-!
# Moments and one-sided bounds for independent trials

The variance bound uses the second factorial moment. All tail statements
are finite expectations of indicator functions.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

/-- Indicator of a decidable event in a finite experiment. -/
def bit (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

@[simp] theorem bit_true {P : Prop} [Decidable P] (h : P) : bit P = 1 := ite_eq_left h
@[simp] theorem bit_false {P : Prop} [Decidable P] (h : ¬P) : bit P = 0 := ite_eq_right h

theorem bit_nn (P : Prop) [Decidable P] : 0 ≤ bit P := by unfold bit; split <;> simp

theorem bit_le {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · rw [bit_true hp, bit_true (h hp)]
  · rw [bit_false hp]
    exact bit_nn _

theorem bit_le_one (P : Prop) [Decidable P] : bit P ≤ 1 := by unfold bit; split <;> simp

/-- The second moment about any center is bounded by the mean plus
the squared distance from that center to the mean. -/
theorem count_square (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    countMean S p (fun j ↦ ((j:ℝ) - a)^2) ≤ (∑ i ∈ S, p i) + ((∑ i ∈ S, p i)-a)^2 := by
  have he : (fun j : ℕ ↦ ((j:ℝ)-a)^2) =
      fun j : ℕ ↦ (j.descFactorial 2 : ℝ) + (1-2*a)*j + a^2 := by
    funext j
    cases j with
    | zero => simp
    | succ j => simp; ring
  rw [he, countMean_add, countMean_add, countMean_const, countMean_mul, countMean_id]
  change factorialMoment S p 2 + _ + _ ≤ _
  linarith only [fm_two_le hp]

theorem variance (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) :
    countMean S p (fun j ↦ ((j:ℝ) - ∑ i ∈ S, p i)^2) ≤ ∑ i ∈ S, p i := by
  simpa using count_square hp (∑ i ∈ S, p i)

/-- Chebyshev bound for any event that forces a specified squared deviation. -/
theorem count_tail (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 < a)
    (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ j, P j → a^2 ≤ ((j:ℝ) - ∑ i ∈ S, p i)^2) :
    countMean S p (fun j ↦ bit (P j)) ≤ (∑ i ∈ S, p i)/a^2 := by
  rw [le_div_iff₀' (by positivity), ← countMean_mul]
  refine (countMean_mono hp ?_).trans (variance hp)
  intro j
  by_cases hj : P j
  · rw [bit_true hj, mul_one]; exact h j hj
  · rw [bit_false hj, mul_zero]; exact sq_nonneg _

theorem count_markov (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 < a)
    (P : ℕ → Prop) [DecidablePred P] (h : ∀ j, P j → a ≤ j) :
    countMean S p (fun j ↦ bit (P j)) ≤ (∑ i ∈ S, p i)/a := by
  rw [le_div_iff₀' ha, ← countMean_mul, ← countMean_id]
  apply countMean_mono hp
  intro j
  by_cases hj : P j
  · rw [bit_true hj, mul_one]; exact h j hj
  · rw [bit_false hj, mul_zero]; exact Nat.cast_nonneg _

end KUnitProphet
