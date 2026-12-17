module

public import KUnitProphet.High

/-!
# Clipping premiums at the upper cutoff

A linear weight between the two thresholds gives a single Bernoulli
comparison for the entire premium outside the upper tier.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

namespace Two.High

variable {I : Instance n} {A : Anchor I 2} (H : High A)

/-- Eligibility weight of a clipped premium, equal to one above the upper cutoff. -/
def clip (x : ℝ) : Coin :=
  if h : A.t < x then
    if e : x < H.u then
      ⟨(x-A.t)/(H.u-A.t), div_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr H.above),
        (div_le_one (sub_pos.mpr (h.trans e))).mpr (by linarith)⟩
    else 1
  else 0

/-- Label probabilities in the auxiliary clipped comparison. -/
abbrev z := prob I H.clip

theorem z_mem (i : Fin n) : H.z i ∈ Set.Icc (0 : ℝ) 1 := prob_mem I _ _

theorem q_le_z (i : Fin n) : H.q i ≤ H.z i := by
  refine prob_mono I (fun x ↦ ?_) i
  by_cases h : A.t < x
  · by_cases e : x < H.u
    · rw [cut_below _ e]
      exact (H.clip x).property.1
    · simpa [clip, h, e] using (cut H.u H.r x).property.2
  · rw [H.zero (le_of_not_gt h)]
    exact (H.clip x).property.1

theorem z_le_p (i : Fin n) : H.z i ≤ A.p i := by
  refine prob_mono I (fun x ↦ ?_) i
  by_cases h : A.t < x
  · rw [cut_above _ h]
    exact (H.clip x).property.2
  · simpa [clip, h] using (cut A.t A.r x).property.1

theorem clip_eq (x : ℝ) :
    max (x-A.t) 0 = (H.u-A.t)*H.clip x + max (x-H.u) 0 := by
  rcases le_or_gt x A.t with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr (h.trans H.above))]
    simp [clip, h.not_gt]
  rw [max_eq_left (sub_nonneg.mpr h.le)]
  rcases lt_or_ge x H.u with e | e
  · rw [max_eq_right (sub_nonpos.mpr e.le)]
    simp [clip, h, e, mul_div_cancel₀ _ (sub_pos.mpr (h.trans e)).ne']
  · rw [max_eq_left (sub_nonneg.mpr e)]
    simp [clip, h, e.not_gt]

theorem premium_eq (i : Fin n) :
    premium I A.t i = (H.u-A.t)*H.z i + premium I H.u i := by
  unfold z prob premium
  rw [← Law.mean_mul, ← Law.mean_add]
  exact Law.mean_congr _ fun x _ ↦ H.clip_eq x

theorem bonus_le : (H.u-A.t) * (∑ i, (H.z i)^2) ≤ A.bonus := by
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [H.premium_eq, sq, mul_left_comm]
  exact mul_le_mul (H.z_le_p i) (le_add_of_nonneg_right (premium_nn ..))
    (mul_nonneg (sub_nonneg.mpr H.above) (H.z_mem i).1) (A.mem i).1

/-- Premium outside the upper tier. -/
def rest := ∑ i, (premium I A.t i - H.highPay i)

theorem rest_eq : H.rest = (H.u-A.t)*((∑ i, H.z i)-H.mass) := by
  unfold rest mass
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [H.premium_eq, H.pay_eq]
  ring

/-- The floor shortfall and the overflow of the clipped premium comparison
can both be charged to the gap between the envelope and the prophet. -/
theorem offline {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) A.t) (r : Coin) :
    prophet I 2 + (A.t-v)*(2 - capped 2 univ (prob I (cut v r))) +
      (H.u-A.t)*overflow 2 univ H.z ≤ envelope I 2 A.t := by
  have hx (x : ℝ) : x ≤ v + (A.t-v)*cut v r x + (H.u-A.t)*H.clip x + max (x-H.u) 0 := by
    rw [add_assoc, ← H.clip_eq]
    rcases le_or_gt x v with h | h
    · linarith only [h, mul_nonneg (sub_nonneg.mpr hv.2) (cut v r x).property.1,
        le_max_right (x-A.t) 0]
    · rw [cut_above _ h]
      change x ≤ v + (A.t-v)*1 + _
      linarith [le_max_left (x-A.t) 0]
  have he := prophet_components I 2 hv.1 (sub_nonneg.mpr hv.2) (sub_nonneg.mpr H.above)
    (cut v r) H.clip hx
  have hu : (∑ i, premium I A.t i) = (H.u-A.t)*(∑ i, H.z i) + ∑ i, premium I H.u i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ H.premium_eq i
  rw [envelope, hu, overflow]
  unfold z
  norm_num at he ⊢
  linarith only [he]

end Two.High

end KUnitProphet
