module

public import KUnitProphet.Direct.Prefix

/-!
# A tagged trial and a second moment

Expanding the count as a sum singles out a successful trial. Shifting
the remaining count gives sharp one-sided bounds without any division
by a trial probability.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

/-- Expanding the successful count as a sum over its labels. -/
theorem count_weight (S : Finset ι) (p : ι → ℝ) (f : ℕ → ℝ) :
    countMean S p (fun j ↦ (j:ℝ)*f j) =
      ∑ i ∈ S, p i * countMean (S.erase i) p (fun j ↦ f (j+1)) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    have h (j : ℕ) : ((j+1:ℕ):ℝ)*f (j+1) = (j:ℝ)*f (j+1) + f (j+1) := by push_cast; ring
    rw [countMean_insert _ hi, sum_insert hi, erase_insert hi]
    simp only [h, countMean_add, ih]
    rw [mul_add (p i), ← add_assoc, add_comm _ (p i * countMean S p _), mul_sum, mul_sum,
      ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    rw [erase_insert_of_ne (show i ≠ j by rintro rfl; contradiction),
      countMean_insert _ (notMem_mono (erase_subset j S) hi)]
    ring

variable (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1)

include hp

/-- For an increasing observable, deleting a trial can only decrease its mean. -/
theorem delete_le {i : ι} (hi : i ∈ S) {f : ℕ → ℝ} (hf : ∀ j, f j ≤ f (j+1)) :
    countMean (S.erase i) p f ≤ countMean S p f := by
  have he := countMean_step p (notMem_erase i S) f
  rw [insert_erase hi] at he
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (hp i hi).1
    (countMean_nn (fun _ hj ↦ hp _ (mem_of_mem_erase hj)) fun j ↦ sub_nonneg.mpr (hf j)))

theorem weight_upper (f : ℕ → ℝ) (hf : ∀ j, f j ≤ f (j+1)) :
    countMean S p (fun j ↦ (j:ℝ)*f j) ≤
      (∑ i ∈ S, p i) * countMean S p (fun j ↦ f (j+1)) := by
  rw [count_weight, sum_mul]
  exact sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (delete_le hp hi fun j ↦ hf (j+1)) (hp i hi).1

theorem weight_lower (f : ℕ → ℝ) (hf : ∀ j, f (j+1) ≤ f j) :
    (∑ i ∈ S, p i) * countMean S p (fun j ↦ f (j+1)) ≤
      countMean S p (fun j ↦ (j:ℝ)*f j) := by
  have h := weight_upper hp (fun j ↦ 0 - f j) (fun j ↦ sub_le_sub_left (hf j) _)
  simp only [mul_sub, mul_zero, countMean_sub, countMean_const] at h
  linarith

/-- Cauchy on the event where the observable can be nonzero. -/
theorem count_cauchy (f g : ℕ → ℝ) (he : ∀ j, g j * f j = f j) (hs : ∀ j, g j ^ 2 = g j) :
    countMean S p f ^ 2 ≤ countMean S p g * countMean S p (fun j ↦ f j ^ 2) := by
  let w (T : Finset ι) := (∏ i ∈ T, p i) * (∏ i ∈ S \ T, (1 - p i))
  have hw (T : Finset ι) (hT : T ∈ S.powerset) : 0 ≤ w T :=
    mul_nonneg (prod_nonneg fun i hi ↦ (hp i (mem_powerset.mp hT hi)).1)
      (prod_nonneg fun i hi ↦ sub_nonneg.mpr (hp i (mem_sdiff.mp hi).1).2)
  have h := sum_mul_sq_le_sq_mul_sq S.powerset
    (fun T ↦ Real.sqrt (w T) * g T.card) (fun T ↦ Real.sqrt (w T) * f T.card)
  have e (T : Finset ι) (ht : T ∈ S.powerset) :
      Real.sqrt (w T) * g T.card * (Real.sqrt (w T) * f T.card) = w T * f T.card := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw T ht), he]
  rw [sum_congr rfl e] at h
  simp only [mul_pow, hs] at h
  have heq (a : ℕ → ℝ) :
      (∑ T ∈ S.powerset, Real.sqrt (w T) ^ 2 * a T.card) = countMean S p a :=
    sum_congr rfl fun T ht ↦ by rw [Real.sq_sqrt (hw T ht)]
  rwa [heq, heq (fun j ↦ f j ^ 2)] at h

end KUnitProphet.Direct
