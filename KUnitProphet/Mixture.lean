module

public import KUnitProphet.Product

/-!
# Independent thinning

The count observable is affine in each coordinate. Independent randomization
of its parameters can therefore be averaged coordinate by coordinate, even
with a payoff factor supported on a disjoint family of labels.
-/

public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ} {α : Type} (L : Fin n → Law α)

/-- Factor two products of single-label observables with disjoint label sets. -/
theorem joint_separate {T S : Finset (Fin n)} (hd : Disjoint T S)
    (w v : Fin n → α → ℝ) :
    joint L (fun x ↦ (∏ i ∈ T, w i (x i)) * ∏ j ∈ S, v j (x j)) =
      (∏ i ∈ T, (L i).mean (w i)) * ∏ j ∈ S, (L j).mean (v j) := by
  let g (i : Fin n) (x : α) := if i ∈ T then w i x else v i x
  have e (x : Fin n → α) : (∏ i ∈ T ∪ S, g i (x i)) =
      (∏ i ∈ T, w i (x i)) * ∏ j ∈ S, v j (x j) := by
    rw [prod_union hd]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi ↦ by simp [g, hi])
      (prod_congr rfl fun j hj ↦ by simp [g, disjoint_right.mp hd hj])
  simp_rw [← e]
  rw [joint_prod_on, prod_union hd]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi ↦ by simp [g, hi])
    (prod_congr rfl fun j hj ↦ by simp [g, disjoint_right.mp hd hj])

private theorem weight {S U : Finset (Fin n)} (h : U ⊆ S) (p : Fin n → ℝ) :
    (∏ i ∈ S, if i ∈ U then p i else 1 - p i) =
      (∏ i ∈ U, p i) * ∏ i ∈ S \ U, (1 - p i) := by
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr h, filter_notMem_eq_sdiff]

/-- If the random parameters are independent across labels, the unconditional
count law has their means as parameters. A disjoint product can be factored off. -/
theorem joint_marked {T S : Finset (Fin n)} (hd : Disjoint T S)
    (w p : Fin n → α → ℝ) (f : ℕ → ℝ) :
    joint L (fun x ↦ (∏ i ∈ T, w i (x i)) *
      countMean S (fun i ↦ p i (x i)) f) =
      (∏ i ∈ T, (L i).mean (w i)) * countMean S (fun i ↦ (L i).mean (p i)) f := by
  simp only [countMean, mul_sum]
  rw [joint_sum]
  refine sum_congr rfl fun U hU ↦ ?_
  let v (i : Fin n) (a : α) := if i ∈ U then p i a else 1 - p i a
  have hm (i) : (L i).mean (v i) =
      if i ∈ U then (L i).mean (p i) else 1 - (L i).mean (p i) := by
    by_cases hi : i ∈ U <;> simp [v, hi, Law.mean_sub]
  have e := joint_separate L hd w v
  simp only [hm, weight (mem_powerset.mp hU)] at e
  unfold v at e
  simp only [weight (mem_powerset.mp hU)] at e
  simpa only [← mul_assoc, joint_mul_right] using congrArg (· * f U.card) e

/-- Independent labels can be averaged before forming the count law. -/
theorem joint_count (S : Finset (Fin n)) (p : Fin n → α → ℝ) (f : ℕ → ℝ) :
    joint L (fun x ↦ countMean S (fun i ↦ p i (x i)) f) =
      countMean S (fun i ↦ (L i).mean (p i)) f := by
  simpa using joint_marked L (T := ∅) (S := S) (by simp) (fun _ _ ↦ 1) p f

/-- Remove a focal label before counting rivals to preserve the focal price factor. -/
theorem joint_tag {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (w : α → ℝ) (p : Fin n → α → ℝ) (f : ℕ → ℝ) :
    joint L (fun x ↦ w (x i) * countMean S (fun j ↦ p j (x j)) f) =
      (L i).mean w * countMean S (fun j ↦ (L j).mean (p j)) f := by
  simpa using joint_marked L (T := {i}) (S := S) (by simpa) (fun _ ↦ w) p f

end KUnitProphet
