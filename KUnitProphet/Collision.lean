module

public import KUnitProphet.CountOrder

/-!
# A one-hit collision bound

Two slots can lose reach through a rival meeting one earlier hit,
or through two new hits. The latter term is bounded by the squared total change.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p q : ι → ℝ}

/-- Adding eligibility can only decrease vacancy. -/
theorem vacancy_anti (k : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ i ∈ S, q i ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ i ∈ S, p i ≤ q i) :
    countMean S q (vacancy k) ≤ countMean S p (vacancy k) := by
  have h : ∀ j, 1 - vacancy k j ≤ 1 - vacancy k (j+1) := by
    intro j
    unfold vacancy
    split_ifs <;> norm_num1
    omega
  have he := count_increase hp hq hle (f := fun j ↦ 1 - vacancy k j) h
  rw [countMean_sub, countMean_sub, countMean_const, countMean_const] at he
  linarith only [he]

/-- A changed rival can remove the second slot only when exactly one other
hit is present. Compare that chance with the baseline after removing this rival. -/
theorem collision_two (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ i ∈ S, q i ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ i ∈ S, p i ≤ q i) :
    countMean S p (vacancy 2) - countMean S q (vacancy 2) ≤
    (∑ i ∈ S, (q i - p i) * hist (S.erase i) p 1) + (∑ i ∈ S, (q i - p i))^2 := by
  obtain ⟨r, hr, he⟩ := count_switch S q p (vacancy 2)
  have hf : (fun j ↦ vacancy 2 (j+1) - vacancy 2 j) =
      (fun j ↦ (-1 : ℝ) * if j = 1 then 1 else 0) := by
    funext j
    rcases j with _ | _ | j <;> simp [vacancy]
  rw [he, sq, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have ha (j) (hj : j ∈ S.erase i) : p j ≤ r i j ∧ r i j ≤ q j := by
    rcases hr i j with e | e <;> rw [e] <;> simp [hle j (mem_of_mem_erase hj)]
  have hb (j) (hj : j ∈ S.erase i) : r i j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hp j (mem_of_mem_erase hj)).1.trans (ha j hj).1,
      (ha j hj).2.trans (hq j (mem_of_mem_erase hj)).2⟩
  have hx := hist_one_le (fun j hj ↦ hp j (mem_of_mem_erase hj)) hb (fun j hj ↦ (ha j hj).1)
  have hd : ∑ j ∈ S.erase i, (r i j - p j) ≤ ∑ j ∈ S, (q j - p j) :=
    (sum_le_sum fun j hj ↦ sub_le_sub (ha j hj).2 le_rfl).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset i S) fun j hj _ ↦ sub_nonneg.mpr (hle j hj))
  rw [hf, countMean_mul, ← mul_add]
  convert mul_le_mul_of_nonneg_left (hx.trans (add_le_add_right hd _))
    (sub_nonneg.mpr (hle i hi)) using 1
  unfold hist
  ring

/-- The chance that two earlier trials already fill the capacity is bounded
by the expected number of unordered pairs. -/
theorem vacancy_two (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) :
    1 - (∑ i ∈ S, p i)^2 / 2 ≤ countMean S p (vacancy 2) := by
  have h (j : ℕ) : 1 - vacancy 2 j ≤ (1/2 : ℝ) * j.descFactorial 2 := by
    rcases j with _ | _ | j
    · simp [vacancy]
    · simp [vacancy]
    simp [vacancy]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have he := countMean_mono hp (f := fun j ↦ 1 - vacancy 2 j) h
  rw [countMean_sub, countMean_const, countMean_mul] at he
  change 1 - _ ≤ 1/2 * factorialMoment S p 2 at he
  linarith only [he, fm_two_le hp]

end KUnitProphet
