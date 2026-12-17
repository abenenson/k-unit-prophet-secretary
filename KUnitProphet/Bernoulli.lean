module

public import KUnitProphet.Counts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Finite Bernoulli expectations

Removing one coordinate gives a two-term recurrence for arbitrary functions
of the number of successes. Deterministic trials and zero trials are allowed.
-/

public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {i : ι} {p : ι → ℝ}

/-- The empty count is zero with certainty. -/
@[simp] theorem countMean_empty (p : ι → ℝ) (f : ℕ → ℝ) :
    countMean ∅ p f = f 0 := by
  simp [countMean]

/-- Condition on one independent trial by partitioning the subsets of successes. -/
theorem countMean_insert (p : ι → ℝ) (hi : i ∉ S) (f : ℕ → ℝ) :
    countMean (insert i S) p f =
      (1-p i) * countMean S p f + p i * countMean S p (fun j ↦ f (j+1)) := by
  have hn (T : Finset ι) (hT : T ∈ S.powerset) : i ∉ T :=
    fun h ↦ hi (mem_powerset.mp hT h)
  have hd : Disjoint S.powerset (S.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro T hT hm
    obtain ⟨U, _, rfl⟩ := mem_image.mp hm
    exact hn _ hT (mem_insert_self _ _)
  have hj : Set.InjOn (insert i : Finset ι → Finset ι) ↑S.powerset := by
    intro T ht U hu he
    simpa only [erase_insert (hn _ ht), erase_insert (hn _ hu)]
      using congrArg (fun s : Finset ι ↦ s.erase i) he
  unfold countMean
  rw [powerset_insert, sum_union hd, sum_image hj, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun T ht ↦ ?_
    rw [insert_sdiff_of_notMem _ (hn T ht), prod_insert (fun h ↦ hi (mem_sdiff.mp h).1)]
    ring
  · refine sum_congr rfl fun T ht ↦ ?_
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hi, prod_insert (hn _ ht),
      card_insert_of_notMem (hn _ ht)]
    ring

/-- Only probabilities on the trial set matter. -/
theorem countMean_congr {q : ι → ℝ} (hp : ∀ i ∈ S, p i = q i) (f : ℕ → ℝ) :
    countMean S p f = countMean S q f := by
  refine sum_congr rfl fun T ht ↦ ?_
  rw [prod_congr rfl (fun i hi ↦ hp i (mem_powerset.mp ht hi)),
    prod_congr (s₁ := S \ T) rfl (fun i hi ↦ congrArg (1 - ·) (hp i (mem_sdiff.mp hi).1))]

/-- Constant functions have their constant expectation. -/
@[simp] theorem countMean_const (S : Finset ι) (p : ι → ℝ) (c : ℝ) :
    countMean S p (fun _ ↦ c) = c := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [countMean_insert _ hi, ih]
    ring

/-- Pointwise comparison under feasible probabilities. -/
theorem countMean_mono (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    {f g : ℕ → ℝ} (hfg : ∀ j, f j ≤ g j) : countMean S p f ≤ countMean S p g := by
  refine sum_le_sum fun T ht ↦ mul_le_mul_of_nonneg_left (hfg _) (mul_nonneg ?_ ?_)
  · exact prod_nonneg fun i hi ↦ (hp i (mem_powerset.mp ht hi)).1
  · exact prod_nonneg fun i hi ↦ sub_nonneg.mpr (hp i (mem_sdiff.mp hi).1).2

/-- Zero capacity has zero utilization. -/
@[simp] theorem capped_zero (S : Finset ι) (p : ι → ℝ) : capped 0 S p = 0 := by
  simp [capped]

/-- Conditional on one success, one less slot is left for the other trials. -/
theorem capped_insert (p : ι → ℝ) (hi : i ∉ S) (k : ℕ) :
    capped (k+1) (insert i S) p =
      (1-p i) * capped (k+1) S p + p i * (1+capped k S p) := by
  unfold capped
  rw [countMean_insert _ hi]
  have he : countMean S p (fun j ↦ (↑(min (k+1) (j+1)) : ℝ)) =
      countMean S p (fun _ ↦ 1) + countMean S p (fun j ↦ ↑(min k j)) := by
    unfold countMean
    rw [← sum_add_distrib]
    refine sum_congr rfl fun T _ ↦ ?_
    simp only [show min (k+1) (T.card+1) = min k T.card + 1 by omega]
    push_cast
    ring
  rw [he, countMean_const]

end KUnitProphet
