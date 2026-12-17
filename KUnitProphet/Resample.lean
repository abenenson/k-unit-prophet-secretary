module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Refreshing a coordinate of a finite product

An independent fresh draw at one label preserves the product law.
Fubini then places that draw outside the integral over the other offers.
-/

@[expose] public noncomputable section

namespace KUnitProphet.General

open Finset MeasureTheory

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

/-- Refresh coordinate i using an independent draw, leaving the other coordinates intact. -/
theorem resample (i : ι) :
    MeasurePreserving (fun z : ℝ × (ι → ℝ) ↦ Function.update z.2 i z.1)
      ((μ i).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable (fun z : ℝ × (ι → ℝ) ↦ Function.update z.2 i z.1) :=
    measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have he : (fun z : ℝ × (ι → ℝ) ↦ Function.update z.2 i z.1) ⁻¹' Set.univ.pi s =
      s i ×ˢ (↑(univ.erase i) : Set ι).pi s := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
      mem_coe, mem_erase, mem_univ, and_true]
    constructor
    · intro h
      exact ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩
    · rintro ⟨hi, ht⟩ j
      by_cases hj : j = i
      · subst j
        simpa
      · simpa [hj] using ht j hj
  rw [Measure.map_apply hm (.univ_pi hs), he, Measure.prod_prod, Measure.pi_pi_finset,
      mul_prod_erase _ (fun j ↦ μ j (s j)) (mem_univ i)]


/-- Integrate over the newly revealed offer first in the outer integral.
The old value at this coordinate is unused in the inner integral. -/
theorem integral_resample (i : ι) {f : (ι → ℝ) → ℝ} (hf : Integrable f (Measure.pi μ)) :
    (∫ x, f x ∂Measure.pi μ) =
      ∫ v, ∫ x, f (Function.update x i v) ∂Measure.pi μ ∂μ i := by
  have hm := resample μ i
  have hcomp := (hm.integrable_comp hf.aestronglyMeasurable).mpr hf
  have he := integral_map hm.measurable.aemeasurable
    (f := f) (by rw [hm.map_eq]; exact hf.aestronglyMeasurable)
  rw [hm.map_eq] at he
  change Integrable (fun z : ℝ × (ι → ℝ) ↦ f (Function.update z.2 i z.1)) _ at hcomp
  rw [he, integral_prod _ hcomp]

end KUnitProphet.General
