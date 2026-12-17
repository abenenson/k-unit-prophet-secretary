module

public import KUnitProphet.Product

/-!
# The last label in a uniform order
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

section

variable {α β : Type} [Fintype α] (f g : α → ℝ) (c : ℝ)

@[simp] theorem uniform_const [Nonempty α] : uniform (fun _ : α ↦ c) = c := by
  simp [uniform, nsmul_eq_mul]

theorem uniform_mul : uniform (fun a ↦ c * f a) = c * uniform f := by
  simp only [uniform, ← mul_sum, mul_div_assoc]

theorem uniform_add : uniform (fun a ↦ f a + g a) = uniform f + uniform g := by
  simp [uniform, sum_add_distrib, add_div]

theorem uniform_sub : uniform (fun a ↦ f a - g a) = uniform f - uniform g := by
  simp [uniform, sum_sub_distrib, sub_div]

theorem uniform_sum (S : Finset β) (w : β → α → ℝ) :
    uniform (fun a ↦ ∑ i ∈ S, w i a) = ∑ i ∈ S, uniform (w i) := by
  simp only [uniform, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

end

/-- Ranks here are functions from labels to their positions. -/
abbrev Rank (n : ℕ) := Equiv.Perm (Fin n)

private def lastIn (S : Finset (Fin n)) (i : Fin n) (r : Rank n) : ℝ :=
  if ∀ j ∈ S, r j ≤ r i then 1 else 0

private theorem lastIn_eq {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    uniform (lastIn S i) = uniform (lastIn S j) := by
  rw [← uniform_reindex (Equiv.mulRight (Equiv.swap i j)) (lastIn S i)]
  congr 1
  funext r
  have hs (a : Fin n) (ha : a ∈ S) : Equiv.swap i j a ∈ S := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have he : (∀ a ∈ S, r (Equiv.swap i j a) ≤ r j) ↔ (∀ a ∈ S, r a ≤ r j) := by
    refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ h _ (hs _ ha)⟩
    simpa using h _ (hs _ ha)
  simp [lastIn, Equiv.Perm.mul_apply, he]

private theorem lastIn_sum {S : Finset (Fin n)} (hs : S.Nonempty) (r : Rank n) :
    ∑ i ∈ S, lastIn S i r = 1 := by
  obtain ⟨i, hi, hm⟩ := exists_max_image S r hs
  rw [sum_eq_single_of_mem i hi]
  · exact ite_eq_left hm
  · intro j hj hji
    exact ite_eq_right fun h ↦ hji (r.injective (le_antisymm (hm j hj) (h i hi)))

/-- Indicator that every member of T precedes i. -/
def ahead (T : Finset (Fin n)) (i : Fin n) (r : Rank n) : ℝ :=
  if ∀ j ∈ T, r j < r i then 1 else 0

/-- Among a tagged label and m others, its chance of arriving last is 1/(m+1). -/
theorem uniform_ahead {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) :
    uniform (ahead T i) = 1 / (T.card + 1 : ℝ) := by
  let S := insert i T
  have his : i ∈ S := mem_insert_self ..
  have he : ahead T i = lastIn S i := by
    funext r
    have hl (j : Fin n) (hj : j ∈ T) : r j ≠ r i := fun e ↦ hi ((r.injective e) ▸ hj)
    simp only [ahead, lastIn, S, forall_mem_insert, le_refl, true_and]
    congr 1
    exact propext ⟨fun h j hj ↦ (h j hj).le, fun h j hj ↦ (h j hj).lt_of_ne (hl j hj)⟩
  rw [he, eq_div_iff (by positivity), mul_comm]
  calc
    _ = ∑ _ ∈ S, uniform (lastIn S i) := by simp [S, card_insert_of_notMem hi]
    _ = ∑ j ∈ S, uniform (lastIn S j) := sum_congr rfl fun _ hj ↦ lastIn_eq his hj
    _ = 1 := by
      rw [← uniform_sum, show (fun r ↦ ∑ j ∈ S, lastIn S j r) = fun _ ↦ 1 from
        funext (lastIn_sum ⟨i, his⟩), uniform_const]

end KUnitProphet
