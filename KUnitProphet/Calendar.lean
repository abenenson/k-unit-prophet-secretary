module

public import KUnitProphet.Displacement
public import KUnitProphet.MarkBridge

/-!
# Symmetry of the independent date experiment

While the prices and their marks are held fixed, renaming all the
date assignments and permuting the tie order leaves the calendar law invariant.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Expectation in bucket order, still conditional on the entire marked price tape. -/
def calendar (D : Law ℕ) (F : (Fin n → ℕ) → List (Fin n) → ℝ) :=
  joint (fun _ : Fin n ↦ D) fun d ↦ uniform fun σ : Rank n ↦ F d (byDate d (List.ofFn σ))

variable (D : Law ℕ) (F H : (Fin n → ℕ) → List (Fin n) → ℝ)

theorem calendar_mono (h : ∀ d l, Ordered d l → F d l ≤ H d l) :
    calendar D F ≤ calendar D H := by
  apply joint_mono
  intro d _
  exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ ↦ h d _ (ordered_date d σ)) (by positivity)

theorem calendar_add :
    calendar D (fun d l ↦ F d l + H d l) = calendar D F + calendar D H := by
  simp only [calendar, uniform_add, joint_add]

theorem calendar_sub :
    calendar D (fun d l ↦ F d l - H d l) = calendar D F - calendar D H := by
  simp only [calendar, uniform_sub, joint_sub]

theorem calendar_mul (c : ℝ) :
    calendar D (fun d l ↦ c * F d l) = c * calendar D F := by
  simp only [calendar, uniform_mul, joint_mul]

theorem calendar_sum {α : Type} (S : Finset α) (f : α → (Fin n → ℕ) → List (Fin n) → ℝ) :
    calendar D (fun d l ↦ ∑ i ∈ S, f i d l) = ∑ i ∈ S, calendar D (f i) := by
  simp only [calendar, uniform_sum, joint_sum]

theorem calendar_dates (f : (Fin n → ℕ) → ℝ) :
    calendar D (fun d _ ↦ f d) = joint (fun _ ↦ D) f := by
  simp [calendar]

theorem calendar_relabel (τ : Rank n)
    (h : ∀ d l, F (d ∘ τ) l = H d (l.map τ)) : calendar D F = calendar D H := by
  unfold calendar
  rw [← joint_reindex D τ]
  congr 1
  funext d
  rw [← uniform_reindex (Equiv.mulLeft τ)
    (fun σ : Rank n ↦ H d (byDate d (List.ofFn σ)))]
  congr 1
  funext σ
  rw [h, byDate, List.map_mergeSort
    (f := τ) (r := fun i j ↦ decide ((d ∘ τ) i ≤ (d ∘ τ) j))
    (s := fun i j ↦ decide (d i ≤ d j)) (fun _ _ _ _ ↦ rfl), List.map_ofFn]
  rfl

theorem pick_relabel (G : Guard) (d : Fin n → ℕ) (m : Fin n → Mark)
    (τ : Rank n) (l : List (Fin n)) (k : ℕ) (i : Fin n) :
    τ i ∈ pick G d m (l.map τ) k ↔ i ∈ pick G (d ∘ τ) (m ∘ τ) l k := by
  induction l generalizing k with
  | nil => simp [pick]
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.map_cons, pick, pick]
      simp only [Function.comp_apply]
      split <;> simp [ih]

/-- Static tags have the same selection probability even when their prices
differ. The equality holds conditional on every fixed vector of marks. -/
theorem calendar_exchange (G : Guard) (m : Fin n → Mark) (k : ℕ)
    {i j : Fin n} (he : m i = m j) :
    (calendar D fun d l ↦ bit (i ∈ pick G d m l k)) =
      calendar D fun d l ↦ bit (j ∈ pick G d m l k) := by
  let τ := Equiv.swap i j
  have hm : m ∘ τ = m := by
    funext a
    simp only [Function.comp_apply, τ, Equiv.swap_apply_def]
    split_ifs <;> grind
  refine calendar_relabel D _ _ τ fun d l ↦ ?_
  have hh := pick_relabel G d m τ l k i
  rw [hm, show τ i = j from Equiv.swap_apply_left ..] at hh
  simp [hh]

end KUnitProphet
