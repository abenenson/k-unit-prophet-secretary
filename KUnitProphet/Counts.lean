module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Independent Bernoulli counts

The count is the number of potential successes, including successes after capacity
runs out. The capped count and the chance of accepting one extra eligible arrival
are distinct observables of this same count.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι]

/-- Average a function of the number of successes among independent trials.
The intended parameters satisfy `0 ≤ p i ≤ 1` for all `i ∈ S`. -/
def countMean (S : Finset ι) (p : ι → ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (∏ i ∈ T, p i) * (∏ i ∈ S \ T, (1 - p i)) * f T.card

/-- Expected number of successes that fit in `k` slots. -/
def capped (k : ℕ) (S : Finset ι) (p : ι → ℝ) : ℝ :=
  countMean S p fun j ↦ ↑(min k j)

/-- Expected chance that an extra success has rank at most `k` in uniform order. -/
def acceptance (k : ℕ) (S : Finset ι) (p : ι → ℝ) : ℝ :=
  countMean S p fun j ↦ min 1 ((k : ℝ) / (j + 1))

/-- Expected capped count for a Poisson variable of mean `x ≥ 0`, in finite form. -/
def poissonCap (k : ℕ) (x : ℝ) : ℝ :=
  k - Real.exp (-x) * ∑ j ∈ range k, ((k : ℝ) - j) * x ^ j / j.factorial

/-- The correlation-gap constant for positive capacity `k`. -/
def gamma (k : ℕ) : ℝ :=
  1 - Real.exp (-(k : ℝ)) * (k : ℝ) ^ k / k.factorial

end KUnitProphet
