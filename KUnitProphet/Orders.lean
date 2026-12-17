module

public import KUnitProphet.Bounds
public import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin

/-!
# Independent samples and uniform order

Changing the names of independent identically distributed coordinates does
not change the product expectation. Changing the order of a fixed list of
positions does not change the uniform arrival law.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ} {α β : Type}

/-- Average over a finite uniform choice. -/
def uniform [Fintype α] (f : α → ℝ) := (∑ a, f a) / Fintype.card α

/-- Reindex a finite average by a permutation. -/
theorem uniform_reindex [Fintype α] (e : Equiv.Perm α) (f : α → ℝ) :
    uniform (fun i ↦ f (e i)) = uniform f := by
  rw [uniform, uniform, Equiv.sum_comp e f]

/-- Exchange the order of two independent product draws. -/
theorem joint_comm {m : ℕ} (L : Fin n → Law α) (M : Fin m → Law β)
    (f : (Fin n → α) → (Fin m → β) → ℝ) :
    joint L (fun x ↦ joint M (f x)) = joint M (fun y ↦ joint L (fun x ↦ f x y)) := by
  simp only [joint, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Exchange an independent product draw and a finite uniform choice. -/
theorem joint_uniform [Fintype β] (L : Fin n → Law α) (f : (Fin n → α) → β → ℝ) :
    joint L (fun x ↦ uniform (f x)) = uniform (fun b ↦ joint L (fun x ↦ f x b)) := by
  simp only [joint, uniform, div_eq_mul_inv, ← mul_assoc, ← sum_mul, mul_sum]
  rw [sum_comm]

/-- A permutation of the coordinates of an iid sample has the same product law. -/
theorem joint_reindex (L : Law α) (σ : Equiv.Perm (Fin n)) (f : (Fin n → α) → ℝ) :
    joint (fun _ ↦ L) (fun x ↦ f (x ∘ σ)) = joint (fun _ ↦ L) f := by
  unfold joint
  refine sum_nbij' (fun x ↦ x ∘ σ) (fun x ↦ x ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
  · exact fun x hx ↦ Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hx (σ i)
  · exact fun x hx ↦ Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hx (σ.symm i)
  · intro x _
    funext i
    simp
  · intro x _
    funext i
    simp
  · intro x _
    exact congrArg (· * f (x ∘ σ)) (Equiv.prod_comp σ (fun i ↦ L.mass (x i))).symm

/-- Any ordering of the positions is the list of images of some permutation. -/
theorem order_perm {l : List (Fin n)} (hl : l.Perm (List.ofFn id)) :
    ∃ τ : Equiv.Perm (Fin n), List.ofFn τ = l := by
  have hlen : l.length = n := hl.length_eq.trans List.length_ofFn
  have hnd : l.Nodup := hl.nodup_iff.mpr (List.nodup_ofFn.mpr Function.injective_id)
  have hall (i : Fin n) : i ∈ l := hl.mem_iff.mpr (by simp [List.mem_ofFn])
  let e := List.Nodup.getEquivOfForallMemList l hnd hall
  refine ⟨(finCongr hlen.symm).trans e, ?_⟩
  apply List.ext_get (by rw [List.length_ofFn, hlen])
  intro i h₁ h₂
  rw [List.get_ofFn]
  rfl

/-- Uniformly assigning labels to any fixed permutation of the positions
gives the same distribution as the standard uniform list of arrivals. -/
theorem uniform_order {l : List (Fin n)} (hl : l.Perm (List.ofFn id))
    (f : List (Fin n) → ℝ) :
    uniform (fun σ : Equiv.Perm (Fin n) ↦ f (l.map σ)) =
    uniform (fun σ : Equiv.Perm (Fin n) ↦ f (List.ofFn σ)) := by
  obtain ⟨τ, rfl⟩ := order_perm hl
  simp only [List.map_ofFn]
  exact uniform_reindex (Equiv.mulRight τ) (fun σ ↦ f (List.ofFn σ))

end KUnitProphet
