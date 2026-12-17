module

public import KUnitProphet.TagCounts

/-!
# Static counts through a date bucket

Thin the static count independently at the right endpoint of a bucket.
The shortage bound tests only outcomes with unused static capacity.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

/-- Count the successes first, then retain each success independently with
probability t. This has exactly the same law as scaling the trial probabilities. -/
theorem thin_count (S : Finset ι) (p : ι → ℝ) (t : ℝ) (f : ℕ → ℝ) :
    countMean S (fun i ↦ t*p i) f =
      countMean S p (fun j ↦ countMean (range j) (fun _ ↦ t) f) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    rw [countMean_insert _ hi, countMean_insert p hi, ih, ih]
    have he (j : ℕ) := countMean_insert (fun _ ↦ t) (notMem_range_self (n := j)) f
    simp only [range_add_one, he, countMean_add, countMean_mul]
    ring

theorem spare_eq (K : ℕ) (S : Finset ι) (p : ι → ℝ) :
    countMean S p (spare K) = K - capped K S p := by
  unfold spare capped
  rw [countMean_sub, countMean_const]

theorem spare_nn (K j : ℕ) : 0 ≤ spare K j :=
  sub_nonneg.mpr (Nat.cast_le.mpr (min_le_left _ _))

/-- A shortage estimate on the full independent static tape. The event of
unused static capacity is tested before dates are assigned. -/
theorem prefix_shortage (k K : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t * countMean S p (spare k) - (t*k-K) * countMean S p (vacancy k) ≤
      countMean S (fun i ↦ t*p i) (spare K) := by
  rw [thin_count, ← countMean_mul, ← countMean_mul, ← countMean_sub]
  refine countMean_mono hp fun j ↦ ?_
  have hm := fun (i : ℕ) (_ : i ∈ range j) ↦ ht
  rcases lt_or_ge j k with hj | hj
  · have ho := overflow_nn K (S := range j) (p := fun _ ↦ t) hm
    rw [overflow, sum_const, card_range, nsmul_eq_mul] at ho
    rw [spare_eq, spare, min_eq_right hj.le, vacancy, ite_eq_left hj]
    linarith only [ho]
  · rw [spare, min_eq_left hj, vacancy, ite_eq_right hj.not_gt, sub_self, mul_zero,
      mul_zero, sub_zero]
    exact countMean_nn hm (spare_nn _)

/-- Adding optional trials costs at most their total probability. Each
label is counted once, with its two mutually exclusive ways of qualifying. -/
theorem add_fillers (K : ℕ) {q : ι → ℝ} (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i ∈ S, 0 ≤ q i) (hs : ∀ i ∈ S, p i + q i ≤ 1) :
    countMean S p (spare K) - ∑ i ∈ S, q i ≤
      countMean S (fun i ↦ p i + q i) (spare K) := by
  have h := overflow_mono K hp (q := fun i ↦ p i + q i)
    (fun i hi ↦ ⟨add_nonneg (hp i hi).1 (hq i hi), hs i hi⟩)
    (fun i hi ↦ le_add_of_nonneg_right (hq i hi))
  rw [overflow, overflow, sum_add_distrib] at h
  rw [spare_eq, spare_eq]
  linarith only [h]

end KUnitProphet.Direct
