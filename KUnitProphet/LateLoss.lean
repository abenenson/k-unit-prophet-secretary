module

public import KUnitProphet.TwoDates
public import KUnitProphet.Pool

/-!
# Changes of reach within the final window

If the new late test adds trials of total unconditional mass m, a
static offer in the final window loses at most m of its acceptance
probability. The first period is unchanged.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

variable {k : ℕ} {S : Finset (Fin n)} {e p q : Fin n → ℝ}

theorem vacancy_loss (k : ℕ) (hp : ∀ j ∈ S, p j ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ j ∈ S, q j ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ j ∈ S, p j ≤ q j) :
    countMean S p (vacancy k) - countMean S q (vacancy k) ≤ ∑ j ∈ S, (q j - p j) := by
  obtain ⟨r, hr, he⟩ := count_switch S p q (vacancy k)
  rw [← neg_sub, he, ← sum_neg_distrib]
  refine sum_le_sum fun j hj ↦ ?_
  have hm (i) (hi : i ∈ S.erase j) : r j i ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hr j i with h | h
    · exact h.symm ▸ hp i (mem_of_mem_erase hi)
    · exact h.symm ▸ hq i (mem_of_mem_erase hi)
  have hd (m : ℕ) : -1 ≤ vacancy k (m+1) - vacancy k m := by
    unfold vacancy
    split_ifs <;> norm_num
  have hu := countMean_mono hm (f := fun _ ↦ -1) hd
  rw [countMean_const] at hu
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (hle j hj))]

private theorem between_mem {a b z : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    a + z*(b-a) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [show a + z*(b-a) = z*b+(1-z)*a by ring]
  exact mix_mem hz hb ha

theorem late_loss (k : ℕ) (he : ∀ j ∈ S, e j ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ j ∈ S, p j ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ j ∈ S, q j ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ j ∈ S, p j ≤ q j) :
    lateChance k S e p - lateChance k S e q ≤ ∑ j ∈ S, (q j - p j) := by
  have hc (w : Fin n → ℝ) :=
    (continuous_affine S e (fun j ↦ w j - e j) (vacancy k)).intervalIntegrable
      (0 : ℝ) 1 (μ := MeasureTheory.volume)
  rw [lateChance, lateChance, ← intervalIntegral.integral_sub (hc p) (hc q)]
  refine (intervalIntegral.integral_mono_on (g := fun _ ↦ ∑ j ∈ S, (q j - p j))
    zero_le_one ((hc p).sub (hc q))
    (continuous_const.intervalIntegrable ..) ?_).trans_eq ?_
  · intro z hz
    refine (vacancy_loss k (S := S)
      (fun j hj ↦ between_mem (he j hj) (hp j hj) hz)
      (fun j hj ↦ between_mem (he j hj) (hq j hj) hz)
      (fun j hj ↦ by nlinarith [hle j hj, hz.1])).trans ?_
    exact sum_le_sum fun j hj ↦ by nlinarith [hle j hj, hz.2]
  · simp

theorem late_ge_final (k : ℕ) (he : ∀ j ∈ S, e j ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ j ∈ S, p j ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ j ∈ S, e j ≤ p j) :
    countMean S p (vacancy k) ≤ lateChance k S e p := by
  have hc := continuous_affine S e (fun j ↦ p j - e j) (vacancy k)
  calc
    _ = ∫ _z in (0 : ℝ)..1, countMean S p (vacancy k) := by simp
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable ..)
        (hc.intervalIntegrable ..) fun z hz ↦ ?_
      exact vacancy_anti k (fun j hj ↦ between_mem (he j hj) (hp j hj) hz)
        hp fun j hj ↦ by nlinarith [hle j hj, hz.2]

theorem vacancy_erase (k : ℕ) (hp : ∀ j ∈ S, p j ∈ Set.Icc (0 : ℝ) 1)
    {i : Fin n} (hi : i ∈ S) :
    countMean S p (vacancy k) ≤ countMean (S.erase i) p (vacancy k) := by
  have h := countMean_step p (notMem_erase i S) (vacancy k)
  rw [insert_erase hi] at h
  rw [h]
  refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hp i hi).1 ?_)
  refine (countMean_mono (fun j hj ↦ hp j (mem_of_mem_erase hj)) (g := fun _ ↦ 0)
    fun j ↦ ?_).trans_eq (countMean_const ..)
  unfold vacancy
  split_ifs <;> norm_num
  omega

end KUnitProphet
