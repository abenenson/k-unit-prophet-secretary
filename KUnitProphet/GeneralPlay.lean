module

public import KUnitProphet.Optimal

/-!
# Realized play under product laws

For a fixed order, measurability follows the observed history through
both coin outcomes. An integrable bound uniform in the history justifies
averaging over orders, even when the offers have unbounded support.
-/

@[expose] public noncomputable section

namespace KUnitProphet.General

open Finset MeasureTheory

variable {n k : ℕ} {π : Policy n}

/-- A fixed-order payoff is Borel in the product draw and in the already
observed prices. Only the next coordinate enters the current decision. -/
theorem measurable_play (hπ : Admissible π) (l : List (Fin n)) (r : ℕ)
    {h : (Fin n → ℝ) → History n} (hh : BorelHistory h) :
    Measurable (fun x ↦ play π x l r (h x)) := by
  induction l generalizing r h with
  | nil => exact measurable_const
  | cons i l ih =>
    cases r with
    | zero => exact measurable_const
    | succ r =>
      have hv := measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) i
      have hp := hπ _ hh (r+1) i _ hv
      have ha := ih r (hh.cons i true hv)
      have hb := ih (r+1) (hh.cons i false hv)
      exact (hp.mul (hv.add ha)).add ((measurable_const.sub hp).mul hb)

private theorem norm_mix_le (p : Coin) {a b c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) :
    ‖Bellman.mix p a b‖ ≤ c := by
  unfold Bellman.mix
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg p.property.1,
    Real.norm_of_nonneg (sub_nonneg.mpr p.property.2)]
  exact (Bellman.mix_le p ha hb).trans_eq (max_self _)

variable (I : Instance n k)

/-- A single sum of absolute offers controls every initial history and
stock, with repetitions allowed in the fixed list. -/
private theorem play_envelope (hk : 0 < k) (π : Policy n) (l : List (Fin n)) :
    ∃ f : (Fin n → ℝ) → ℝ, Integrable f (Measure.pi I.law) ∧
      ∀ r h x, ‖play π x l r h‖ ≤ f x := by
  induction l with
  | nil => exact ⟨fun _ ↦ 0, integrable_const _, fun _ _ _ ↦ by simp [play]⟩
  | cons i l ih =>
    obtain ⟨f,hf,hb⟩ := ih
    have hi := ((measurePreserving_eval I.law i).integrable_comp
      measurable_id.aestronglyMeasurable).mpr (integrable_offer I hk i)
    refine ⟨fun x ↦ ‖x i‖ + f x, hi.norm.add hf, ?_⟩
    intro r h x
    cases r with
    | zero =>
      rw [play, norm_zero]
      exact add_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hb 0 h x))
    | succ r =>
      rw [play]
      exact norm_mix_le (π h (r+1) i (x i))
        ((norm_add_le _ _).trans (add_le_add le_rfl (hb r _ x)))
        ((hb (r+1) _ x).trans (le_add_of_nonneg_left (norm_nonneg _)))

/-- Every admissible fixed-order payoff is integrable for feasible stock.
At zero capacity this requires no first moments of the individual offers. -/
theorem integrable_play (hπ : Admissible π) (l : List (Fin n)) {r : ℕ}
    (hr : r ≤ k) (h : History n) :
    Integrable (fun x ↦ play π x l r h) (Measure.pi I.law) := by
  rcases eq_zero_or_pos r with rfl | hr'
  · have he (x : Fin n → ℝ) : play π x l 0 h = 0 := by cases l <;> rfl
    simp only [he]
    exact integrable_const _
  have hm := measurable_play hπ l r (BorelHistory.const h)
  obtain ⟨f,hf,hb⟩ := play_envelope I (hr'.trans_le hr) π l
  exact hf.mono' hm.aestronglyMeasurable (.of_forall (hb r h))

/-- Integrability is preserved by averaging over orders of the remaining labels. -/
theorem integrable_draw (m : ℕ) (S : Finset (Fin n))
    (f : List (Fin n) → (Fin n → ℝ) → ℝ)
    (hf : ∀ l, Integrable (f l) (Measure.pi I.law)) :
    Integrable (fun x ↦ draw m S (fun l ↦ f l x)) (Measure.pi I.law) := by
  induction m generalizing S f with
  | zero => exact hf []
  | succ m ih =>
    simp only [draw]
    exact (integrable_finsetSum _ fun i _ ↦
      ih (S.erase i) (fun l ↦ f (i :: l)) (fun l ↦ hf (i :: l))).div_const _

end KUnitProphet.General
