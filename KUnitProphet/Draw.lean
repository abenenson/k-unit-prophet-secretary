module

public import KUnitProphet.Position

/-!
# Uniform sampling without replacement

The next-label recursion gives the permutation average in the model.
Randomly renaming the labels turns every complete list into a uniform order.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Draw m labels successively, each uniform on the remaining set. -/
def draw : ℕ → Finset (Fin n) → (List (Fin n) → ℝ) → ℝ
  | 0, _, f => f []
  | m+1, S, f => (∑ i ∈ S, draw m (S.erase i) (fun l ↦ f (i :: l))) / S.card

variable {m : ℕ} {S : Finset (Fin n)} (hS : S.card = m)
  (f g : List (Fin n) → ℝ)

theorem draw_congr (h : ∀ l : List (Fin n), l.Nodup → l.toFinset = S → f l = g l)
    (hc : S.card = m) : draw m S f = draw m S g := by
  induction m generalizing S f g with
  | zero => exact h [] (by simp) (by simp [card_eq_zero.mp hc])
  | succ m ih =>
    rw [draw, draw]
    congr 1
    refine sum_congr rfl fun i hi ↦ ih _ _ ?_ (by rw [card_erase_of_mem hi, hc]; rfl)
    intro l hl he
    apply h
    · rw [List.nodup_cons]
      exact ⟨by simp [← List.mem_toFinset, he], hl⟩
    · rw [List.toFinset_cons, he, insert_erase hi]

include hS in
theorem draw_const (c : ℝ) : draw m S (fun _ ↦ c) = c := by
  induction m generalizing S with
  | zero => rfl
  | succ m ih =>
    rw [draw, sum_congr rfl (g := fun _ ↦ c) fun i hi ↦
      ih (by rw [card_erase_of_mem hi, hS]; rfl)]
    simp only [sum_const, hS, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity)

theorem draw_add : draw m S (fun l ↦ f l + g l) = draw m S f + draw m S g := by
  induction m generalizing S f g with
  | zero => rfl
  | succ m ih => simp only [draw, ih, sum_add_distrib, add_div]

theorem draw_mul (a : ℝ) : draw m S (fun l ↦ a * f l) = a * draw m S f := by
  induction m generalizing S f with
  | zero => rfl
  | succ m ih => simp only [draw, ih, ← mul_sum, mul_div_assoc]

private theorem draw_rename (σ : Rank n) :
    draw m (S.map σ.toEmbedding) f = draw m S (fun l ↦ f (l.map σ)) := by
  induction m generalizing S f with
  | zero => rfl
  | succ m ih =>
    simp only [draw, sum_map, card_map, ← map_erase, ih, List.map_cons]
    rfl

private theorem draw_uniform (F : Rank n → List (Fin n) → ℝ) :
    draw m S (fun l ↦ uniform fun σ ↦ F σ l) = uniform fun σ ↦ draw m S (F σ) := by
  induction m generalizing S F with
  | zero => rfl
  | succ m ih =>
    rw [draw]
    simp only [ih, draw]
    simp only [uniform, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    ring

/-- Successive uniform draws without replacement reproduce the independent
uniform permutation used in the definition of a policy reward. -/
theorem draw_univ : draw n univ f = uniform (fun σ : Rank n ↦ f (List.ofFn σ)) := by
  let F (σ : Rank n) (l : List (Fin n)) := f (l.map σ)
  have he (σ : Rank n) : draw n univ (F σ) = draw n univ f := by
    unfold F
    rw [← draw_rename, map_univ_equiv]
  have hc : (univ : Finset (Fin n)).card = n := by simp
  calc
    _ = draw n univ (fun l ↦ uniform fun σ ↦ F σ l) := by
      rw [draw_uniform]
      simp only [he, uniform_const]
    _ = draw n univ (fun _ ↦ uniform fun σ : Rank n ↦ f (List.ofFn σ)) := by
      refine draw_congr _ _ (fun l hl hs ↦ uniform_order ?_ f) hc
      apply (List.perm_ext_iff_of_nodup hl (List.nodup_ofFn.mpr Function.injective_id)).mpr
      intro i
      rw [← List.mem_toFinset, hs]
      simp [List.mem_ofFn]
    _ = _ := draw_const hc _

end KUnitProphet
