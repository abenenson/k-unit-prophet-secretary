module

public import KUnitProphet.Embedding
public import KUnitProphet.Rounding
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dyadic approximation of the k-unit game

Rounding each coordinate down gives a finite game. Its prophet values
converge to the original benchmark, while its online values never exceed
the general Bellman value.
-/

@[expose] public noncomputable section

namespace KUnitProphet

namespace General

open Finset MeasureTheory Filter

open scoped Topology

variable {n k : ℕ}

/-- Truncate and round every coordinate on the same grid. -/
def truncate (j : ℕ) (x : Fin n → ℝ) (i : Fin n) := roundDown j (x i)

theorem truncate_measurable (j : ℕ) : Measurable (truncate (n := n) j) :=
  Measurable.of_eval fun i ↦ (roundDown_measurable j).comp (measurable_pi_apply i)

variable (I : Instance n k)

/-- Monotone convergence for the expected top-k sum on the product draw. -/
theorem limit_prophet :
    Tendsto (fun j ↦ ∫ x, topK k (truncate j x) ∂Measure.pi I.law) atTop (𝓝 (prophet I)) := by
  refine integral_tendsto_of_tendsto_of_monotone (f := fun j x ↦ topK k (truncate j x))
    (fun j ↦ I.finite.mono' ((topK_continuous k).measurable.comp
      (truncate_measurable j)).aestronglyMeasurable ?_) I.finite ?_ ?_
  · filter_upwards [ae_nonneg I] with x hx
    rw [Real.norm_of_nonneg (topK_nn k (truncate j x))]
    exact topK_mono k fun i ↦ roundDown_le j (hx i)
  · filter_upwards [ae_nonneg I] with x hx
    exact fun _ _ hab ↦ topK_mono k fun i ↦ roundDown_mono (hx i) hab
  · filter_upwards [ae_nonneg I] with x hx
    exact ((topK_continuous k).tendsto x).comp
      (tendsto_pi_nhds.mpr fun i ↦ roundDown_tendsto (hx i))

/-- Marginal distribution after rounding one observation. -/
def rounded (j : ℕ) (i : Fin n) := (I.law i).map (roundDown j)

instance rounded_prob (j : ℕ) (i : Fin n) : IsProbabilityMeasure (rounded I j i) :=
  (Measure.isProbabilityMeasure_map_iff (roundDown_measurable j).aemeasurable).mpr (I.prob i)

/-- All rounded marginals admit a simultaneous finite-support representation. -/
theorem rounded_finite (j : ℕ) :
    ∃ J : KUnitProphet.Instance n, ∀ i, Represents (rounded I j i) (J i) := by
  have hs (i : Fin n) : ∀ᵐ x ∂rounded I j i, x ∈ grid j := by
    apply (ae_map_iff (roundDown_measurable j).aemeasurable
      (grid j).finite_toSet.measurableSet).mpr
    exact Eventually.of_forall (roundDown_mem j)
  choose J hJ using fun i ↦ finite_law (grid j) (hs i) (grid_nn j)
  exact ⟨J, hJ⟩

variable (j : ℕ) {J : KUnitProphet.Instance n}
  (h : ∀ i, Represents (rounded I j i) (J i))

include h

/-- The finite prophet integral equals the rounded benchmark on the original
product space. In particular, rounding preserves independence. -/
theorem rounded_prophet :
    KUnitProphet.prophet J k = ∫ x, topK k (truncate j x) ∂Measure.pi I.law := by
  have hi : ∀ i, SigmaFinite ((I.law i).map (roundDown j)) :=
    fun i ↦ inferInstanceAs (SigmaFinite (rounded I j i))
  have hm : (Measure.pi I.law).map (truncate j) = Measure.pi (rounded I j) :=
    Measure.pi_map_pi (μ := I.law) (f := fun _ ↦ roundDown j)
      (fun _ ↦ (roundDown_measurable j).aemeasurable)
  rw [KUnitProphet.prophet, ← joint_eq h, ← hm]
  exact integral_map (truncate_measurable j).aemeasurable
    (topK_continuous k).measurable.aestronglyMeasurable

/-- At each subset and remaining capacity, the rounded Bellman value is bounded
by the original one. The two branches retain their respective numbers of slots. -/
theorem rounded_bellman (m : ℕ) (S : Finset (Fin n)) (r : ℕ) (hr : r ≤ k) :
    bellman J m S r ≤ Bellman.value (mean I) m S r := by
  unfold bellman
  induction m generalizing S r with
  | zero => exact le_rfl
  | succ m ih =>
    cases r with
    | zero => exact le_rfl
    | succ r =>
      rw [Bellman.value, Bellman.value]
      refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
      let f (v : ℝ) := max (v + Bellman.value (means J) m (S.erase i) r)
        (Bellman.value (means J) m (S.erase i) (r+1))
      have hf : Measurable f := (measurable_id.add measurable_const).max measurable_const
      have hi : Integrable f (rounded I j i) := by
        have he := Measure.restrict_eq_self_of_ae_mem (μ := rounded I j i)
          (s := ((J i).support : Set ℝ)) (h i).almost
        have hl : IntegrableOn f ((J i).support : Set ℝ) (rounded I j i) := IntegrableOn.finset
        rwa [IntegrableOn, he] at hl
      rw [means, ← (h i).integral f, rounded, integral_map
        (roundDown_measurable j).aemeasurable hf.aestronglyMeasurable]
      refine integral_mono_ae (hi.comp_aemeasurable (roundDown_measurable j).aemeasurable)
        (integrable_step I (by omega) i _ _) ?_
      filter_upwards [I.nonneg i] with v hv
      exact max_le_max (add_le_add (roundDown_le j hv) (ih _ _ (Nat.le_of_succ_le hr)))
        (ih _ _ hr)

/-- The original policy supremum for the finite rounded game is bounded by
the general online value. -/
theorem rounded_online : KUnitProphet.online J k ≤ online I := by
  rw [online_eq_bellman]
  exact rounded_bellman I j h n univ k le_rfl

end General
end KUnitProphet
