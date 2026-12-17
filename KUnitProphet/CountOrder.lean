module

public import KUnitProphet.Overflow

/-!
# Comparing independent counts

For two ordered vectors of probabilities, telescope one coordinate at a
time. Each marginal has the law of a count with that coordinate erased.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p q : ι → ℝ}

private theorem hybrid_step (S : Finset ι) (p q : ι → ℝ) (f : ℕ → ℝ)
    (T : Finset ι) (i : ι) (hi : i ∈ S) (ht : i ∉ T) :
    countMean S (fun j ↦ if j ∈ insert i T then q j else p j) f -
      countMean S (fun j ↦ if j ∈ T then q j else p j) f =
    (q i - p i) * countMean (S.erase i) (fun j ↦ if j ∈ T then q j else p j)
      (fun d ↦ f (d+1) - f d) := by
  let r (j : ι) := if j ∈ T then q j else p j
  let u (j : ι) := if j ∈ insert i T then q j else p j
  have e (w : ι → ℝ) := countMean_step w (notMem_erase i S) f
  simp only [insert_erase hi] at e
  have he (j : ι) (hj : j ∈ S.erase i) : u j = r j := by
    simp [u, r, (mem_erase.mp hj).1]
  rw [e u, e r, countMean_congr he, countMean_congr he, show u i = q i by simp [u],
    show r i = p i by simp [r, ht]]
  unfold r
  ring

/-- The change in an observable is a sum over individual switches. For each
switch, its rivals have probabilities taken coordinatewise from the endpoints. -/
theorem count_switch (S : Finset ι) (p q : ι → ℝ) (f : ℕ → ℝ) :
    ∃ r : ι → ι → ℝ, (∀ i j, r i j = p j ∨ r i j = q j) ∧
      countMean S q f - countMean S p f =
        ∑ i ∈ S, (q i - p i) * countMean (S.erase i) (r i) (fun d ↦ f (d+1) - f d) := by
  have aux (T : Finset ι) (hs : T ⊆ S) :
      ∃ r : ι → ι → ℝ, (∀ i j, r i j = p j ∨ r i j = q j) ∧
        countMean S (fun j ↦ if j ∈ T then q j else p j) f - countMean S p f =
          ∑ i ∈ T, (q i - p i) * countMean (S.erase i) (r i) (fun d ↦ f (d+1) - f d) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ p, by simp, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨r, hr, he⟩ := ih ((subset_insert _ _).trans hs)
      let a (j : ι) := if j ∈ T then q j else p j
      refine ⟨fun j ↦ if j = i then a else r j, ?_, ?_⟩
      · intro j l
        by_cases h : j = i
        · by_cases h' : l ∈ T <;> simp [h, a, h']
        · simpa [h] using hr j l
      · rw [sum_insert hi]
        simp only [↓reduceIte]
        rw [← hybrid_step S p q f T i (hs (mem_insert_self ..)) hi,
          ← sub_add_sub_cancel _ (countMean S a f) (countMean S p f)]
        congr 1
        rw [he]
        exact sum_congr rfl fun j hj ↦ by simp [show j ≠ i by rintro rfl; contradiction]
  obtain ⟨r, hr, he⟩ := aux S (Subset.rfl)
  rw [countMean_congr (q := q) (fun i hi ↦ ite_eq_left hi)] at he
  exact ⟨r, hr, he⟩

/-- Increasing any trial probabilities increases every increasing count statistic. -/
theorem count_increase (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ i ∈ S, q i ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ i ∈ S, p i ≤ q i)
    {f : ℕ → ℝ} (hf : ∀ j, f j ≤ f (j+1)) :
    countMean S p f ≤ countMean S q f := by
  obtain ⟨r, hr, he⟩ := count_switch S p q f
  rw [← sub_nonneg, he]
  refine sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.mpr (hle i hi))
    (countMean_nn ?_ fun j ↦ sub_nonneg.mpr (hf j))
  intro j hj
  rcases hr i j with e | e
  · exact e.symm ▸ hp _ (mem_of_mem_erase hj)
  · exact e.symm ▸ hq _ (mem_of_mem_erase hj)

theorem capped_mono (k : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ i ∈ S, q i ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ i ∈ S, p i ≤ q i) :
    capped k S p ≤ capped k S q :=
  count_increase hp hq hle fun _ ↦ Nat.cast_le.mpr (min_le_min_left _ (Nat.le_succ _))

/-- The change in the chance of exactly one hit is bounded by the sum of
the increases in trial probabilities. -/
theorem hist_one_le (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ i ∈ S, q i ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ i ∈ S, p i ≤ q i) :
    hist S q 1 ≤ hist S p 1 + ∑ i ∈ S, (q i - p i) := by
  rw [add_comm, ← sub_le_iff_le_add, hist, hist]
  obtain ⟨r, hr, he⟩ := count_switch S p q (fun j ↦ if j = 1 then 1 else 0)
  rw [he]
  refine sum_le_sum fun i hi ↦ mul_le_of_le_one_right (sub_nonneg.mpr (hle i hi)) ?_
  refine (countMean_mono ?_ (g := fun _ ↦ 1) fun j ↦ ?_).trans_eq (countMean_const ..)
  · intro j hj
    rcases hr i j with e | e
    · exact e.symm ▸ hp _ (mem_of_mem_erase hj)
    · exact e.symm ▸ hq _ (mem_of_mem_erase hj)
  · split_ifs <;> norm_num

end KUnitProphet
