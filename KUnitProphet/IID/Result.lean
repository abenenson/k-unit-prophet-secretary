module

public import KUnitProphet.IID.Finite
public import KUnitProphet.TwoSlotConstant

/-! # Identical laws and the strict two-slot comparison -/

@[expose] public noncomputable section

namespace KUnitProphet

private def sureOne : Prize where
  support := {1}
  mass _ := 1
  nonneg := by simp
  total := by simp
  value_nonneg := by simp

/-- For any finite horizon and independent, identically distributed nonnegative
offers with finite expected top-two sum, the optimal expected reward is at
least five sixths of the expected top-two sum. -/
theorem iid_two_slot_general {n : ℕ} (I : General.Instance n 2)
    (hi : ∀ i j, I.law i = I.law j) :
    (5/6:ℝ)*General.prophet I ≤ General.online I := by
  refine le_of_tendsto ((General.limit_prophet I).const_mul (5/6:ℝ))
    (Filter.Eventually.of_forall fun j ↦ ?_)
  have repr : ∃ P : Prize, ∀ i, General.Represents (General.rounded I j i) P := by
    rcases isEmpty_or_nonempty (Fin n) with he|h
    · exact ⟨sureOne, fun i ↦ isEmptyElim i⟩
    obtain ⟨i⟩ := h
    obtain ⟨J,hJ⟩ := General.rounded_finite I j
    refine ⟨J i, fun r ↦ ?_⟩
    rw [show General.rounded I j r = General.rounded I j i by
      unfold General.rounded
      rw [hi r i]]
    exact hJ i
  obtain ⟨P,hP⟩ := repr
  rw [← General.rounded_prophet I j (J := fun _ ↦ P) hP]
  exact (iid_two_slot n P).trans (General.rounded_online I j (J := fun _ ↦ P) hP)

/-- All optimal two-slot ratios over all finite label counts and independent
identically distributed nonnegative laws with positive finite expected top-two sum. -/
def General.iidTwoSlotRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (I : General.Instance n 2), (∀ i j, I.law i = I.law j) ∧
    0 < General.prophet I ∧ r = General.online I / General.prophet I}

/-- Infimum of the optimal expected online reward divided by the expected
top-two sum, over all finite horizons and all independent identically
distributed nonnegative offers with positive finite expected top-two sum. -/
def General.iidTwoSlotConstant : ℝ := sInf General.iidTwoSlotRatios

/-- A single sure unit offer gives a member of the IID ratio set. -/
theorem General.iidTwoSlotRatios_nonempty : General.iidTwoSlotRatios.Nonempty := by
  let J := fun _ : Fin 1 ↦ sureOne
  refine ⟨_, 1, General.embed J 2, fun _ _ ↦ rfl, ?_, rfl⟩
  rw [General.prophet_embed, ← KUnitProphet.online_of_capacity J 2 (by decide)]
  unfold J
  rw [IID.online_eq]
  norm_num [IID.both, IID.values, IID.excess, sureOne, Law.mean]

/-- The IID ratio set inherits the general two-slot lower bound. -/
theorem General.iidTwoSlotRatios_bddBelow : BddBelow General.iidTwoSlotRatios := by
  apply General.twoSlotRatios_bddBelow.mono
  rintro r ⟨n,I,_,hp,hr⟩
  exact ⟨n,I,hp,hr⟩

/-- The two-choice constant for identical laws is at least five sixths. -/
theorem iid_two_slot_constant_lower : (5/6:ℝ) ≤ General.iidTwoSlotConstant := by
  refine le_csInf General.iidTwoSlotRatios_nonempty ?_
  rintro r ⟨n,I,hi,hp,rfl⟩
  exact (le_div_iff₀ hp).mpr (iid_two_slot_general I hi)

/-- With two slots, the random-order constant for independent nonnegative
laws is strictly below the constant for independent identical laws. -/
theorem two_slot_separation :
    General.twoSlotConstant < 8315/10000 ∧ (8315/10000:ℝ) < 5/6 ∧
      (5/6:ℝ) ≤ General.iidTwoSlotConstant := by
  exact ⟨two_slot_constant_bounds_general.2, by norm_num, iid_two_slot_constant_lower⟩

end KUnitProphet
