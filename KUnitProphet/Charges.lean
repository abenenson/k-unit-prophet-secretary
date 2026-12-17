module

public import KUnitProphet.Clipped

/-!
# Charging the costs of the delayed gate

The static gate pays for the lower cutoff with floor slack. Its excess
rank advantage and the clipped overflow pay for discarded premiums.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

namespace Two

theorem cost_nn : 0 ≤ cost := by norm_num [cost]

theorem b_nn : 0 ≤ b := by norm_num [b]

theorem weight_nn : 0 ≤ b + cost*gamma 2 :=
  add_nonneg b_nn (mul_nonneg cost_nn (gamma_pos (by decide)).le)

namespace High

variable {I : Instance n} {A : Anchor I 2} (H : High A)

theorem time_mem : time H.mass ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := time_bounds H.mass_mem
  exact ⟨by linarith, by linarith⟩

theorem premium_charge :
    time H.mass * H.rest ≤
      cost * (gamma 2 * ((H.u-A.t)*overflow 2 univ H.z) + A.bonus/16) := by
  rw [H.rest_eq]
  rcases H.above.eq_or_lt with e | h
  · rw [e, sub_self]
    simpa using mul_nonneg cost_nn (div_nonneg A.bonus_nn (show (0:ℝ) ≤ 16 by norm_num))
  have hm : H.mass = tier := H.full h
  have hl : tier ≤ ∑ i, H.z i := hm.ge.trans (sum_le_sum fun i _ ↦ H.q_le_z i)
  have hu : ∑ i, H.z i ≤ 2 := by
    exact (sum_le_sum fun i _ ↦ H.z_le_p i).trans (by simpa using A.mean_le)
  have hp := fun i (_ : i ∈ univ) ↦ H.z_mem i
  have ho := overflow_two_lower hp hu hl
  have hg := mul_le_mul_of_nonneg_right (show 7/10 ≤ gamma 2 by linarith [gamma_bounds.1])
    (overflow_nn 2 hp)
  have hq : (4*tier/48)*((∑ i, H.z i)-tier) ≤
      gamma 2 * overflow 2 univ H.z + (∑ i, H.z i^2)/16 := by
    linarith only [ho, hg, sq_nonneg ((∑ i, H.z i) - 2*tier)]
  have hw := sub_nonneg.mpr H.above
  rw [hm]
  refine (mul_le_mul_of_nonneg_right premium_cost
    (mul_nonneg hw (sub_nonneg.mpr hl))).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ cost_nn
  linarith only [mul_le_mul_of_nonneg_left hq hw, H.bonus_le]

theorem high_credit :
    2 * credit H.mass ≤ time H.mass * capped 2 univ H.q := by
  have ho := overflow_two_upper (S := univ) fun i _ ↦ H.mem i
  change H.mass - capped 2 univ H.q ≤ H.mass^3/6 at ho
  have hm : H.mass ≤ 29/100 := H.upper
  have he : H.mass^3 ≤ (29/100)^2 * H.mass := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ H.mass_mem.1 hm 2) H.mass_mem.1
  have hc : 94/100 * H.mass ≤ capped 2 univ H.q := by linarith [H.mass_mem.1]
  unfold credit
  linarith only [mul_le_mul_of_nonneg_left hc H.time_mem.1]

theorem floor_charge {y : ℝ}
    (hy : time H.mass * capped 2 univ H.q + (1-time H.mass)*y ≤ 2*b) :
    2*b ≤ (b + cost*gamma 2) * (2-y) := by
  have hm : 0 < 1 - time H.mass := by linarith [(time_bounds H.mass_mem).2]
  have hd : 2*(1 - time H.mass - b + credit H.mass) ≤ (1-time H.mass)*(2-y) := by
    linarith only [H.high_credit, hy]
  apply (mul_le_mul_iff_right₀ hm).mp
  linarith only [floor_cost H.mass_mem, mul_le_mul_of_nonneg_left hd weight_nn]

/-- The weighted sum of delayed and static payoffs covers the target.
This is homogeneous in prices and includes a zero prophet benchmark. -/
theorem combine {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) A.t) (r : Coin)
    (hy : time H.mass * capped 2 univ H.q +
      (1-time H.mass)*capped 2 univ (prob I (cut v r)) ≤ 2*b)
    {d : ℝ} (hd : 2*b*v + b*(∑ i, premium I A.t i) - time H.mass*H.rest ≤ d) :
    (1+cost) * ((73206/100000) * prophet I 2) ≤ d + cost * A.gate.reward I 2 := by
  have hu := mul_le_mul_of_nonneg_left (H.offline hv r) weight_nn
  have hs := mul_le_mul_of_nonneg_left A.two_lower cost_nn
  have hf := mul_le_mul_of_nonneg_left (H.floor_charge hy) (sub_nonneg.mpr hv.2)
  have ho := mul_nonneg b_nn (mul_nonneg (sub_nonneg.mpr H.above)
    (overflow_nn 2 (S := univ) fun i _ ↦ H.z_mem i))
  have hm := mul_le_mul_of_nonneg_right margin (prophet_nn I 2)
  unfold envelope at hu hs
  push_cast at hu hs
  linarith only [hu, hs, hf, ho, hm, hd, H.premium_charge]

end High
end Two
end KUnitProphet
