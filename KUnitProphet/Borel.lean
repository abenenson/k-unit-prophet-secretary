module

public import KUnitProphet.General

/-!
# Borel decisions with full recall

A fixed pattern of labels and decisions leaves the observed prices as
the Borel parameters. Integrating over future observations preserves
measurability in all these prices.
-/

@[expose] public noncomputable section

namespace KUnitProphet

namespace General

open Finset MeasureTheory Filter

variable {n k : ℕ}

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Parametrized history with fixed labels and decisions and measurable prices. -/
inductive BorelHistory : (X → History n) → Prop where
  | nil : BorelHistory (fun _ ↦ [])
  | cons {h : X → History n} (hh : BorelHistory h) (i : Fin n) (b : Bool)
      {v : X → ℝ} (hv : Measurable v) : BorelHistory (fun x ↦ (i, v x, b) :: h x)

theorem BorelHistory.comp {h : X → History n} (hh : BorelHistory h)
    {f : Y → X} (hf : Measurable f) : BorelHistory (fun y ↦ h (f y)) := by
  induction hh with
  | nil => exact .nil
  | cons _ i b hv ih => exact .cons ih i b (hv.comp hf)

theorem BorelHistory.const (h : History n) : BorelHistory (fun _ : X ↦ h) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons ih a.1 a.2.2 measurable_const

theorem BorelHistory.remaining {h : X → History n} (hh : BorelHistory h) (x y : X) :
    Bellman.remaining (h x) = Bellman.remaining (h y) := by
  induction hh with
  | nil => rfl
  | cons _ _ _ _ ih => simp only [Bellman.remaining, ih]

/-- For every fixed label and decision history, the probability of accepting
is Borel in all observed prices, including the current one. -/
def Admissible (π : Policy n) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (h : X → History n), BorelHistory h →
    ∀ (r : ℕ) (i : Fin n) (v : X → ℝ), Measurable v →
      Measurable (fun x ↦ (π (h x) r i (v x) : ℝ))

variable (I : Instance n k)

/-- The optimal policy uses a deterministic threshold given the unseen set and
the remaining number of slots. -/
theorem optimal_admissible : Admissible (Bellman.optimal (mean I)) := by
  intro X _ h hh r i v hv
  rcases isEmpty_or_nonempty X with he | hx
  · exact measurable_const' fun y ↦ isEmptyElim y
  let x := Classical.choice hx
  simp only [Bellman.optimal]
  simp_rw [fun y ↦ hh.remaining y x]
  simp only [apply_ite Subtype.val]
  exact Measurable.ite (measurableSet_le measurable_const (hv.add measurable_const))
    measurable_const measurable_const

variable {π : Policy n}

/-- A Borel policy has a measurable continuation payoff for each fixed
pattern of observed labels and past decisions. -/
theorem measurable_eval (hπ : Admissible π) (m : ℕ) (S : Finset (Fin n))
    (r : ℕ) {h : X → History n} (hh : BorelHistory h) :
    Measurable (fun x ↦ Bellman.eval (mean I) π m S r (h x)) := by
  induction m generalizing S X r with
  | zero => exact measurable_const
  | succ m ih =>
    cases r with
    | zero => exact measurable_const
    | succ r =>
      simp only [Bellman.eval, mean]
      refine Measurable.div_const (Finset.measurable_sum S fun i _ ↦ ?_) _
      have hh' : BorelHistory (fun z : X × ℝ ↦ h z.1) := hh.comp measurable_fst
      have hp := hπ _ hh' (r+1) i Prod.snd measurable_snd
      have ha := ih (S.erase i) r (hh'.cons i true measurable_snd)
      have hb := ih (S.erase i) (r+1) (hh'.cons i false measurable_snd)
      have hm := (hp.mul (measurable_snd.add ha)).add
        (((measurable_const (a := (1 : ℝ))).sub hp).mul hb)
      exact (hm.stronglyMeasurable.integral_prod_right' (ν := I.law i)).measurable

/-- The integrand at an arrival is measurable in the new offer, including
both possible continuations. -/
theorem measurable_step (hπ : Admissible π) (m : ℕ) (S : Finset (Fin n))
    (r : ℕ) (h : History n) (i : Fin n) :
    Measurable (fun v ↦ Bellman.mix (π h (r+1) i v)
      (v + Bellman.eval (mean I) π m S r ((i, v, true) :: h))
      (Bellman.eval (mean I) π m S (r+1) ((i, v, false) :: h))) := by
  have hh := BorelHistory.const (X := ℝ) h
  have hp := hπ _ hh (r+1) i id measurable_id
  have ha := measurable_eval I hπ m S r (hh.cons i true measurable_id)
  have hb := measurable_eval I hπ m S (r+1) (hh.cons i false measurable_id)
  exact (hp.mul (measurable_id.add ha)).add ((measurable_const.sub hp).mul hb)

end General
end KUnitProphet
