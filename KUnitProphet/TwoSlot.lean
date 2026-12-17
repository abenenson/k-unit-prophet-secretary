module

public import KUnitProphet.Delayed

/-!
# A two-slot guarantee of 0.73206

Select the better of a static gate and a calibrated two-period gate
using their rewards under the known laws.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

theorem net_anti (I : Instance n) {v t : ℝ} (hv : v ≤ t) (a : ℝ → Coin) (i : Fin n) :
    net I t a i ≤ net I v a i := by
  apply Law.mean_mono
  intro x _
  exact mul_le_mul_of_nonneg_right (by linarith) (a x).property.1

theorem premium_anti (I : Instance n) {v t : ℝ} (hv : v ≤ t) (i : Fin n) :
    premium I t i ≤ premium I v i :=
  Law.mean_mono _ fun _ _ ↦ max_le_max (by linarith) le_rfl

namespace Two.Delayed

variable {I : Instance n} {A : Anchor I 2} {H : High A} (D : Delayed H)

/-- The upper tier in the early bucket, followed by the calibrated late cutoff. -/
def gate := twoGate (time H.mass) H.time_mem (cut H.u H.r) (cut D.v D.r)

private theorem label_pay (i : Fin n) :
    b * premium I A.t i - time H.mass * (premium I A.t i - H.highPay i) ≤
    time H.mass * (net I D.v (cut H.u H.r) i * acceptance 2 (univ.erase i) H.e) +
    (1-time H.mass) * (net I D.v (cut D.v D.r) i * lateChance 2 (univ.erase i) H.e D.p) := by
  obtain ⟨he, hu, hl⟩ := early_late H.mass_mem
  have ht := H.time_mem
  have h₁ : H.highPay i ≤ net I D.v (cut H.u H.r) i := net_anti I D.floor.2 _ _
  have h₂ : premium I A.t i ≤ net I D.v (cut D.v D.r) i := by
    rw [net_cut]
    exact premium_anti I D.floor.2 i
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul h₁ (H.early_bound i) he
    ((H.pay_nn i).trans h₁)) ht.1
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul h₂ (D.late_bound i) hl
    ((premium_nn ..).trans h₂)) (sub_nonneg.mpr ht.2)
  have hx := mul_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (H.pay_le i)))
  linarith only [ha, hb, hx, mul_le_mul_of_nonneg_right (combined_reach H.mass_mem)
    (premium_nn I A.t i)]

theorem payoff : 2*b*D.v + b*(∑ i, premium I A.t i) - time H.mass*H.rest ≤
    D.gate.reward I 2 := by
  rw [gate, twoGate_reward _ I _ D.v, D.cap, mul_comm D.v, add_sub_assoc,
    High.rest, mul_sum, mul_sum, ← sum_sub_distrib]
  exact add_le_add le_rfl (sum_le_sum fun i _ ↦ D.label_pay i)

theorem either_gate :
    (73206 / 100000 : ℝ) * prophet I 2 ≤ A.gate.reward I 2 ∨
    (73206 / 100000 : ℝ) * prophet I 2 ≤ D.gate.reward I 2 := by
  have h := H.combine D.floor D.r D.blend_bound D.payoff
  by_cases hs : (73206 / 100000 : ℝ) * prophet I 2 ≤ A.gate.reward I 2
  · exact .inl hs
  · right
    linarith only [h, mul_le_mul_of_nonneg_left (not_le.mp hs).le cost_nn]

end Two.Delayed

/-- For independent nonnegative finite-support laws, two slots suffice for
a gate with at most two private date buckets to earn at least 0.73206 times
the expected sum of the two largest offers. -/
theorem two_slot_gate (I : Instance n) : ∃ g : Gate, g.dates.support.card ≤ 2 ∧
    (73206 / 100000 : ℝ) * prophet I 2 ≤ g.reward I 2 := by
  rcases le_total n 2 with hn | hn
  · refine ⟨static (fun _ ↦ 1), by simp, ?_⟩
    rw [static_all I hn]
    exact mul_le_of_le_one_left (prophet_nn ..) (by norm_num)
  obtain ⟨A⟩ := anchor_exists I (by decide : 0 < 2) hn
  obtain ⟨H⟩ := Two.high_exists A
  obtain ⟨D⟩ := Two.delayed_exists H
  rcases D.either_gate with h | h
  · exact ⟨A.gate, by simp [Anchor.gate], h⟩
  · exact ⟨D.gate, by simp [Two.Delayed.gate], h⟩

/-- For independent nonnegative finite-support laws, the optimal two-slot
online reward is at least 0.73206 times the expected offline top-two sum. -/
theorem two_slot (I : Instance n) :
    (73206 / 100000 : ℝ) * prophet I 2 ≤ online I 2 := by
  obtain ⟨g, _, h⟩ := two_slot_gate I
  exact h.trans (Gate.reward_le_online I 2 g)

end KUnitProphet
