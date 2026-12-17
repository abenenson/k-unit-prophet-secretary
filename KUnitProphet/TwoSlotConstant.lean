module

public import KUnitProphet.GeneralResults
public import KUnitProphet.TwoSlotExample.Result

/-!
# The two-slot prophet secretary constants

Take the infimum over all label counts. Positive expected top-two sum
ensures that the ratio of expectations is defined.
-/

@[expose] public noncomputable section

namespace KUnitProphet

/-- Optimal online ratios for all finite-support instances with positive benchmark. -/
def twoSlotRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (I : Instance n), 0 < prophet I 2 ∧ r = online I 2 / prophet I 2}

/-- Infimum of optimal online reward divided by expected top-two sum over all finite
label counts and independent nonnegative finite-support laws with positive benchmark. -/
def twoSlotConstant : ℝ := sInf twoSlotRatios

/-- Optimal online ratios for all general two-slot instances with positive benchmark. -/
def General.twoSlotRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (I : General.Instance n 2), 0 < General.prophet I ∧
    r = General.online I / General.prophet I}

/-- Infimum of optimal online reward divided by expected top-two sum over all finite
label counts and independent nonnegative laws with positive finite expected top-two sum. -/
def General.twoSlotConstant : ℝ := sInf General.twoSlotRatios

theorem twoSlotRatios_nonempty : twoSlotRatios.Nonempty := by
  exact ⟨_, 402, TwoSlotExample.witness, two_slot_example_bound.1, rfl⟩

theorem twoSlotRatios_bddBelow : BddBelow twoSlotRatios := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, I, hp, rfl⟩
  exact le_trans (by norm_num : (0 : ℝ) ≤ 73206 / 100000)
    ((le_div_iff₀ hp).mpr (two_slot I))

theorem General.twoSlotRatios_nonempty : General.twoSlotRatios.Nonempty := by
  exact ⟨_, 402, TwoSlotExample.exampleLaw, two_slot_example_bound_general.1, rfl⟩

theorem General.twoSlotRatios_bddBelow : BddBelow General.twoSlotRatios := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, I, hp, rfl⟩
  exact le_trans (by norm_num : (0 : ℝ) ≤ 73206 / 100000)
    ((le_div_iff₀ hp).mpr (two_slot_general I))

/-- Two-sided bounds for the two-slot constant over finite-support laws. -/
theorem two_slot_constant_bounds :
    (73206 / 100000 : ℝ) ≤ twoSlotConstant ∧ twoSlotConstant < 8315 / 10000 := by
  constructor
  · refine le_csInf twoSlotRatios_nonempty ?_
    rintro _ ⟨n, I, hp, rfl⟩
    exact (le_div_iff₀ hp).mpr (two_slot I)
  · have hm : online TwoSlotExample.witness 2 / prophet TwoSlotExample.witness 2 ∈
        twoSlotRatios := ⟨402, TwoSlotExample.witness, two_slot_example_bound.1, Eq.refl _⟩
    have h : (831494030377093193 : ℝ) / 10^18 < 8315 / 10000 := by norm_num
    exact (csInf_le twoSlotRatios_bddBelow hm).trans_lt (two_slot_example_bound.2.trans h)

set_option maxRecDepth 100000 in
/-- Two-sided bounds for the two-slot constant over general laws. -/
theorem two_slot_constant_bounds_general :
    (73206 / 100000 : ℝ) ≤ General.twoSlotConstant ∧ General.twoSlotConstant < 8315 / 10000 := by
  constructor
  · refine le_csInf General.twoSlotRatios_nonempty ?_
    rintro _ ⟨n, I, hp, rfl⟩
    exact (le_div_iff₀ hp).mpr (two_slot_general I)
  · have hm : General.online TwoSlotExample.exampleLaw / General.prophet TwoSlotExample.exampleLaw ∈
        General.twoSlotRatios := ⟨402, TwoSlotExample.exampleLaw, two_slot_example_bound_general.1, Eq.refl _⟩
    have h : (831494030377093193 : ℝ) / 10^18 < 8315 / 10000 := by norm_num
    exact (csInf_le General.twoSlotRatios_bddBelow hm).trans_lt (two_slot_example_bound_general.2.trans h)

/-- Restricting the two-slot game to finite supports preserves its sharp constant. -/
theorem two_slot_constant_eq_general : twoSlotConstant = General.twoSlotConstant := by
  apply le_antisymm
  · refine le_csInf General.twoSlotRatios_nonempty ?_
    rintro _ ⟨n, I, hp, rfl⟩
    apply (le_div_iff₀ hp).mpr
    refine transfer ?_ I
    intro J
    rcases (prophet_nn J 2).eq_or_lt with h | h
    · simpa only [← h, mul_zero] using two_slot J
    · exact (le_div_iff₀ h).mp (csInf_le twoSlotRatios_bddBelow ⟨n, J, h, rfl⟩)
  · refine le_csInf twoSlotRatios_nonempty ?_
    rintro _ ⟨n, J, hp, rfl⟩
    apply csInf_le General.twoSlotRatios_bddBelow
    refine ⟨n, General.embed J 2, ?_, ?_⟩
    · rwa [General.prophet_embed]
    · rw [General.online_embed, General.prophet_embed]

end KUnitProphet
