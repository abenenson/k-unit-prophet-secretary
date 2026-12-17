module

public import KUnitProphet.Gap
public import KUnitProphet.Offline

/-!
# The price scale and the small-slack case

All estimates are homogeneous in prices. The band width is the anchor
envelope divided by 2000 k, so no normalization by a zero benchmark occurs.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n k : ℕ}

/-- A gate attaining the uniform improvement on a finite-support instance. -/
def Achieves (I : Instance n) (k : ℕ) : Prop :=
  ∃ g : Gate, (gamma k + 1 / (2^52 * Real.sqrt k)) * prophet I k ≤ g.reward I k

namespace Anchor

variable {I : Instance n} (A : Anchor I k)

/-- Natural price scale of the instance at its static threshold. -/
abbrev L := envelope I k A.t

/-- Difference between the price envelope and the actual prophet. -/
def slack := A.L - prophet I k

/-- Width of the band used on either side of the threshold. -/
def width := A.L / (2000*k)

/-- The two methods for small slack assume the price scale is positive. -/
structure Tight (A : Anchor I k) : Prop where
  two : 2 ≤ k
  pos : 0 < A.L
  small : A.slack ≤ A.width * Real.sqrt k / 10000

theorem slack_nn : 0 ≤ A.slack := sub_nonneg.mpr (prophet_le_envelope I k A.nonneg)

theorem L_nn : 0 ≤ A.L := (prophet_nn ..).trans (prophet_le_envelope I k A.nonneg)

theorem width_nn : 0 ≤ A.width := div_nonneg A.L_nn (by positivity)

theorem width_mul : 2000*k*A.width = A.L := by
  have hk := A.pos
  exact mul_div_cancel₀ _ (by positivity)

theorem width_sqrt : A.width * Real.sqrt k ^ 2 = A.L / 2000 := by
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [A.width_mul]

theorem width_pos (ht : A.Tight) : 0 < A.width := by
  have hk := A.pos
  exact div_pos ht.pos (by positivity)

theorem via_prophet (hk : 2 ≤ k) (g : Gate)
    (h : gamma k * prophet I k + A.width * Real.sqrt k / (2*10^12) ≤ g.reward I k) :
    Achieves I k := by
  have hs := sqrt_ge_one hk
  refine ⟨g, ?_⟩
  rw [add_mul]
  refine (add_le_add le_rfl ?_).trans h
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  change prophet I k ≤ _
  have he : prophet I k ≤ A.L := prophet_le_envelope I k A.nonneg
  linarith only [A.width_sqrt, A.L_nn, he]

theorem via_gain (hk : 2 ≤ k) (g : Gate)
    (h : gamma k * A.L + A.width * Real.sqrt k / (2*10^12) ≤ g.reward I k) :
    Achieves I k :=
  A.via_prophet hk g ((add_le_add (mul_le_mul_of_nonneg_left
    (prophet_le_envelope I k A.nonneg) (gamma_pos A.pos).le) le_rfl).trans h)

theorem via_relative (hk : 2 ≤ k) (g : Gate)
    (h : gamma k * A.L + A.L / (10^12 * Real.sqrt k) ≤ g.reward I k) :
    Achieves I k := by
  have hs := sqrt_ge_one hk
  apply A.via_gain hk g
  refine (add_le_add le_rfl ?_).trans h
  rw [le_div_iff₀ (by positivity)]
  linarith only [A.width_sqrt, A.L_nn]

theorem of_loose (hk : 2 ≤ k) (hl : ¬A.Tight) : Achieves I k := by
  apply A.via_prophet hk A.gate
  rcases A.L_nn.eq_or_lt with h | h
  · have hw : A.width = 0 := by rw [width, ← h, zero_div]
    rw [hw, zero_mul, zero_div, add_zero]
    exact (mul_le_mul_of_nonneg_left (prophet_le_envelope I k A.nonneg) (gamma_pos A.pos).le).trans A.lower
  have hu : A.width * Real.sqrt k / 10000 ≤ A.slack :=
    le_of_not_ge (fun e ↦ hl ⟨hk, h, e⟩)
  have he := mul_le_mul_of_nonneg_right (gamma_half hk) A.slack_nn
  have ha := A.lower
  unfold slack at hu he
  have hw := mul_nonneg A.width_nn (Real.sqrt_nonneg (k : ℝ))
  unfold L at *
  linarith only [hu, he, ha, hw]

end Anchor

end KUnitProphet
