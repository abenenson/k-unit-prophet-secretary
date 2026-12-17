module

public import KUnitProphet.Collision

/-!
# Capped counts along increasing mixtures

For comparable probability vectors, mixing independently within each
coordinate retains at least the convex combination of the two capped means.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p q : ι → ℝ}

theorem cap_diff (k : ℕ) :
    (fun j ↦ (↑(min k (j+1)) : ℝ) - ↑(min k j)) = vacancy k := by
  funext j
  unfold vacancy
  split
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    push_cast
    ring
  · rw [min_eq_left (by omega), min_eq_left (by omega), sub_self]

/-- On either side of the evaluation point, leave-one-out vacancies give
an upper supporting linear form along an ordered direction. -/
theorem capped_tangent (k : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ i ∈ S, q i ∈ Set.Icc (0 : ℝ) 1)
    (hc : (∀ i ∈ S, p i ≤ q i) ∨ (∀ i ∈ S, q i ≤ p i)) :
    capped k S q - capped k S p ≤
    ∑ i ∈ S, (q i - p i) * countMean (S.erase i) p (vacancy k) := by
  obtain ⟨r, hr, he⟩ := count_switch S p q (fun j ↦ (↑(min k j) : ℝ))
  rw [capped, capped, he, cap_diff]
  refine sum_le_sum fun i hi ↦ ?_
  have hm (j) (hj : j ∈ S.erase i) : r i j ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hr i j with e | e
    · exact e.symm ▸ hp _ (mem_of_mem_erase hj)
    · exact e.symm ▸ hq _ (mem_of_mem_erase hj)
  have ht := fun j hj ↦ hp j (mem_of_mem_erase (a := i) hj)
  rcases hc with h | h
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (h i hi))
    refine vacancy_anti k ht hm fun j hj ↦ ?_
    rcases hr i j with e | e <;> rw [e]
    exact h j (mem_of_mem_erase hj)
  · apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr (h i hi))
    refine vacancy_anti k hm ht fun j hj ↦ ?_
    rcases hr i j with e | e <;> rw [e]
    exact h j (mem_of_mem_erase hj)

theorem mix_mem {a b h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    h*a + (1-h)*b ∈ Set.Icc (0 : ℝ) 1 :=
  (convex_Icc (0 : ℝ) 1) ha hb hh.1 (sub_nonneg.mpr hh.2) (by ring)

/-- Mixing each independent trial yields at least the mixture of the capped counts. -/
theorem capped_mix (k : ℕ) {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i ∈ S, q i ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ i ∈ S, p i ≤ q i) :
    h*capped k S p + (1-h)*capped k S q ≤
      capped k S (fun i ↦ h*p i + (1-h)*q i) := by
  let m (i) := h*p i + (1-h)*q i
  have hm (i) (hi : i ∈ S) : m i ∈ Set.Icc (0 : ℝ) 1 := mix_mem hh (hp i hi) (hq i hi)
  have hl (i) (hi : i ∈ S) : p i ≤ m i := by unfold m; nlinarith [hh.2, hle i hi]
  have hu (i) (hi : i ∈ S) : m i ≤ q i := by unfold m; nlinarith [hh.1, hle i hi]
  have he := add_le_add
    (mul_le_mul_of_nonneg_left (capped_tangent k hm hp (.inr hl)) hh.1)
    (mul_le_mul_of_nonneg_left (capped_tangent k hm hq (.inl hu)) (sub_nonneg.mpr hh.2))
  rw [mul_sum, mul_sum, ← sum_add_distrib, sum_eq_zero] at he
  · unfold m at he
    linarith only [he]
  · intro i _
    unfold m
    ring

end KUnitProphet
