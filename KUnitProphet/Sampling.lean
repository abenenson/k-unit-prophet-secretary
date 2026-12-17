module

public import KUnitProphet.Product

/-!
# Independent sampling at individual labels

A coordinate can be refreshed independently of all others, and two
vectors of independent samples can be combined label by label.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

variable {α β : Type}

/-- Independent pair law with the two indicated marginals. -/
def Law.pair (L : Law α) (M : Law β) : Law (α × β) where
  support := L.support ×ˢ M.support
  mass := fun x ↦ L.mass x.1 * M.mass x.2
  nonneg := fun x hx ↦ mul_nonneg (L.nonneg _ (mem_product.mp hx).1)
    (M.nonneg _ (mem_product.mp hx).2)
  total := by simp [sum_product, ← mul_sum, M.total, L.total]

theorem Law.mean_pair (L : Law α) (M : Law β) (f : α × β → ℝ) :
    (L.pair M).mean f = L.mean (fun a ↦ M.mean fun b ↦ f (a,b)) := by
  simp [mean, pair, sum_product, mul_sum, mul_assoc]

/-- Combine two independent vectors into a product of independent pairs. -/
theorem joint_pair (L : Fin n → Law α) (M : Fin n → Law β)
    (f : (Fin n → α) → (Fin n → β) → ℝ) :
    (joint L fun x ↦ joint M (f x)) =
      joint (fun i ↦ (L i).pair (M i)) (fun w ↦ f (fun i ↦ (w i).1) (fun i ↦ (w i).2)) := by
  simp only [joint, mul_sum, ← mul_assoc, ← sum_product']
  refine sum_nbij' (fun x i ↦ (x.1 i, x.2 i)) (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))
    ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  · intro x hx
    obtain ⟨h, h'⟩ := mem_product.mp hx
    exact Fintype.mem_piFinset.mpr fun i ↦ mem_product.mpr
      ⟨Fintype.mem_piFinset.mp h i, Fintype.mem_piFinset.mp h' i⟩
  · intro w hw
    have h (i) := mem_product.mp (Fintype.mem_piFinset.mp hw i)
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ (h i).1,
      Fintype.mem_piFinset.mpr fun i ↦ (h i).2⟩
  · intro x _
    simp only [Law.pair, prod_mul_distrib]

/-- Replace one coordinate of a sample by an independent draw from the same law. -/
theorem joint_refresh (L : Fin n → Law α) (i : Fin n) (f : (Fin n → α) → ℝ) :
    joint L f = joint L (fun x ↦ (L i).mean (fun a ↦ f (Function.update x i a))) := by
  let T := Fintype.piFinset fun j ↦ (L j).support
  let sw (w : (Fin n → α) × α) := (Function.update w.1 i w.2, w.1 i)
  have hm (x) (hx : x ∈ T ×ˢ (L i).support) : sw x ∈ T ×ˢ (L i).support := by
    obtain ⟨h, h'⟩ := mem_product.mp hx
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, Fintype.mem_piFinset.mp h i⟩
    by_cases he : j = i
    · simpa [sw, he] using h'
    · simpa [sw, he] using Fintype.mem_piFinset.mp h j
  have hi (w) (_ : w ∈ T ×ˢ (L i).support) : sw (sw w) = w := by simp [sw]
  have he : joint L f = joint L (fun x ↦ (L i).mean (fun _ ↦ f x)) := by simp
  rw [he]
  simp only [joint, Law.mean, mul_sum, ← sum_product']
  refine sum_nbij' sw sw hm hm hi hi ?_
  rintro ⟨x,a⟩ _
  have hp : (∏ j ∈ univ.erase i, (L j).mass (Function.update x i a j)) =
      ∏ j ∈ univ.erase i, (L j).mass (x j) :=
    prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [sw, Function.update_idem, Function.update_eq_self]
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ
    (fun j ↦ (L j).mass (Function.update x i a j)) (mem_univ i), hp, Function.update_self]
  ring

end KUnitProphet
