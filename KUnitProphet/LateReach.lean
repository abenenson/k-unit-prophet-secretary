module

public import KUnitProphet.OneHit

/-!
# Reach in a two-period gate

Here e is the unconditional early mass and p is the full eligible mass.
The reference date spreads all p uniformly through the late bucket.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p e : ι → ℝ}

open intervalIntegral

private theorem one_sq :
    (∫ z in (0 : ℝ)..1, (1-z)^2) = 1/3 := by
  rw [integral_comp_sub_left (fun z : ℝ ↦ z^2) 1, integral_pow]
  norm_num

/-- Vacancy averaged over the first period. -/
theorem early_reach (he : ∀ i ∈ S, e i ∈ Set.Icc (0 : ℝ) 1) :
    1 - (∑ i ∈ S, e i)^2 / 6 ≤ acceptance 2 S e := by
  rw [← integral_vacancy]
  let c := (∑ i ∈ S, e i)^2 / 2
  calc
    _ = ∫ z in (0 : ℝ)..1, 1 - c * z^2 := by
      rw [integral_sub (by exact continuous_const.intervalIntegrable ..)
        (by exact (show Continuous (fun z : ℝ ↦ c*z^2) by fun_prop).intervalIntegrable ..),
        integral_const_mul, integral_pow, integral_const]
      simp
      unfold c
      ring
    _ ≤ _ := by
      refine integral_mono_on zero_le_one ((show Continuous (fun z : ℝ ↦ 1-c*z^2)
        by fun_prop).intervalIntegrable ..) ((continuous_scaled ..).intervalIntegrable ..) ?_
      intro z hz
      have hm (i) (hi : i ∈ S) : z * e i ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hz.1 (he i hi).1, (mul_le_of_le_one_left (he i hi).1 hz.2).trans (he i hi).2⟩
      have h := vacancy_two (p := fun i ↦ z * e i) hm
      rw [← mul_sum] at h
      unfold c
      linarith only [h]

private def err (S : Finset ι) (p e : ι → ℝ) (i : ι) (z : ℝ) :=
  e i * ((1-z) * hist (S.erase i) (fun j ↦ z * p j) 1)

private theorem cont_err (S : Finset ι) (p e : ι → ℝ) (i : ι) :
    Continuous (err S p e i) :=
  continuous_const.mul ((continuous_const.sub continuous_id').mul
    (continuous_scaled (S.erase i) p (fun d ↦ if d = 1 then 1 else 0)))

private theorem err_bound (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ i ∈ S, e i ∈ Set.Icc (0 : ℝ) 1) :
    (∫ z in (0 : ℝ)..1, ∑ i ∈ S, err S p e i z) ≤ (∑ i ∈ S, e i) / 6 := by
  rw [integral_finsetSum (fun i _ ↦ (cont_err S p e i).intervalIntegrable ..),
    div_eq_mul_inv, sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  unfold err
  rw [integral_const_mul, ← one_div]
  exact mul_le_mul_of_nonneg_left
    (one_hit (notMem_erase i S) fun j hj ↦ hp j (mem_of_mem_erase hj)) (he i hi).1

private theorem point_loss (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ i ∈ S, e i ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ i ∈ S, e i ≤ p i)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    countMean S (fun j ↦ z*p j) (vacancy 2) -
      countMean S (fun j ↦ e j + z*(p j-e j)) (vacancy 2) ≤
    (∑ i ∈ S, err S p e i z) + (∑ i ∈ S, e i)^2 * (1-z)^2 := by
  have hm (i) (hi : i ∈ S) : z*p i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hz.1 (hp i hi).1, (mul_le_of_le_one_left (hp i hi).1 hz.2).trans (hp i hi).2⟩
  have hd (i) (hi : i ∈ S) : z*p i ≤ e i + z*(p i-e i) := by
    nlinarith [(he i hi).1, hz.2]
  have hq (i) (hi : i ∈ S) : e i + z*(p i-e i) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hm i hi).1.trans (hd i hi), by nlinarith [hle i hi, hz.2, (hp i hi).2]⟩
  refine (collision_two hm hq hd).trans_eq ?_
  have h (i) : e i + z*(p i-e i) - z*p i = e i * (1-z) := by ring
  simp only [h, ← sum_mul, mul_pow, err, mul_assoc]

/-- A late focal label loses at most D/6 + D²/3 relative to the uniform
rank comparison, where D is the total mass brought forward. -/
theorem late_reach (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ i ∈ S, e i ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ i ∈ S, e i ≤ p i) :
    acceptance 2 S p - (∑ i ∈ S, e i) / 6 - (∑ i ∈ S, e i)^2 / 3 ≤
      ∫ z in (0 : ℝ)..1, countMean S (fun i ↦ e i + z*(p i-e i)) (vacancy 2) := by
  have h₁ := (continuous_scaled S p (vacancy 2)).intervalIntegrable (0 : ℝ) 1
    (μ := MeasureTheory.volume)
  have h₂ := (continuous_affine S e (fun i ↦ p i-e i) (vacancy 2)).intervalIntegrable
    (0 : ℝ) 1 (μ := MeasureTheory.volume)
  have h₃ := (continuous_finsetSum S (fun i _ ↦ cont_err S p e i)).intervalIntegrable
    (0 : ℝ) 1 (μ := MeasureTheory.volume)
  have h₄ := (show Continuous (fun z : ℝ ↦ (∑ i ∈ S, e i)^2 * (1-z)^2)
    by fun_prop).intervalIntegrable (0 : ℝ) 1 (μ := MeasureTheory.volume)
  have h := integral_mono_on zero_le_one (h₁.sub h₂) (h₃.add h₄) (point_loss hp he hle)
  rw [integral_sub h₁ h₂, integral_add h₃ h₄, integral_vacancy, integral_const_mul, one_sq] at h
  linarith only [h, err_bound hp he]

end KUnitProphet
