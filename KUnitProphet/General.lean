module

public import KUnitProphet.FiniteBridge
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Independent nonnegative laws and a finite expected top-k sum

The online value uses the same recursion as the finite game. The only
moment condition is integrability of the realized benchmark.
-/

@[expose] public noncomputable section

namespace KUnitProphet

namespace General

open Finset MeasureTheory Filter

variable {n k : ℕ}

/-- Independent known Borel laws at capacity k. The offers are nonnegative
almost surely and the expected sum of the largest k is finite. -/
structure Instance (n k : ℕ) where
  law : Fin n → Measure ℝ
  prob : ∀ i, IsProbabilityMeasure (law i)
  nonneg : ∀ i, ∀ᵐ x ∂law i, 0 ≤ x
  finite : Integrable (topK k) (Measure.pi law)

attribute [instance] Instance.prob

variable (I : Instance n k)

/-- Expected sum of the best subset of at most k labels in the product draw. -/
def prophet := ∫ x, topK k x ∂Measure.pi I.law

/-- Expected value of one observation at the given label. -/
def mean (i : Fin n) (f : ℝ → ℝ) := ∫ x, f x ∂I.law i

/-- Expected payoff with a uniform unseen label and a fresh independent offer
at each step, using the same history and private coins as in the finite game. -/
def reward (π : Policy n) := Bellman.eval (mean I) π n univ k []

/-- Optimal online value in uniform random order. The theorem
`online_eq_sSup` identifies it with the supremum over Borel policies. -/
def online := Bellman.value (mean I) n univ k

/-- The realized benchmark is a maximum of finitely many continuous functions. -/
theorem topK_continuous (k : ℕ) : Continuous (topK (n := n) k) := by
  apply Continuous.finset_sup'_apply
    (f := fun S : Finset (Fin n) ↦ fun x : Fin n → ℝ ↦
      if S.card ≤ k then ∑ i ∈ S, x i else 0)
  intro S _
  by_cases h : S.card ≤ k
  · simp only [h, ↓reduceIte]
    exact continuous_finsetSum S fun i _ ↦ continuous_apply i
  simp only [h, ↓reduceIte]
  exact continuous_const

theorem topK_nn (k : ℕ) (x : Fin n → ℝ) : 0 ≤ topK k x := by
  simpa using sum_le_topK x (S := ∅) (k := k) (by simp)

theorem topK_mono {x y : Fin n → ℝ} (k : ℕ) (h : x ≤ y) : topK k x ≤ topK k y := by
  apply sup'_le
  intro S _
  split
  · next hc => exact (sum_le_sum fun i _ ↦ h i).trans (sum_le_topK y hc)
  · exact topK_nn k y

theorem ae_nonneg : ∀ᵐ x ∂Measure.pi I.law, ∀ i, 0 ≤ x i := by
  rw [ae_all_iff]
  exact fun i ↦ (measurePreserving_eval I.law i).quasiMeasurePreserving.ae (I.nonneg i)

/-- With a positive capacity, finiteness of the benchmark already controls each law. -/
theorem integrable_offer (hk : 0 < k) (i : Fin n) : Integrable id (I.law i) := by
  apply ((measurePreserving_eval I.law i).integrable_comp measurable_id.aestronglyMeasurable).mp
  refine I.finite.mono' (measurable_pi_apply i).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg I] with x hx
  change ‖x i‖ ≤ topK k x
  rw [Real.norm_of_nonneg (hx i)]
  simpa using sum_le_topK x (S := {i}) (k := k) (by rw [card_singleton]; exact hk)

theorem integrable_step (hk : 0 < k) (i : Fin n) (a b : ℝ) :
    Integrable (fun v ↦ max (v + a) b) (I.law i) :=
  ((integrable_offer I hk i).add (integrable_const a)).sup (integrable_const b)

end General
end KUnitProphet
