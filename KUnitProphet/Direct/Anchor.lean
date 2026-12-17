module

public import KUnitProphet.Direct.Chord
public import KUnitProphet.Direct.Overflow

/-!
# What remains when the anchor falls short

Use the static price envelope as a scale. In units of its band width,
the target extra reward is one fifth of the square root of capacity.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {n k : ℕ} {I : Instance n} {A : Anchor I k}

/-- The finite gate target with the larger uniform coefficient. -/
def Wins (I : Instance n) (k : ℕ) :=
  ∃ g : Gate, (gamma k + 1/(10000*Real.sqrt k)) * prophet I k ≤ g.reward I k

/-- Total expected premium over the calibrated cutoff. -/
abbrev upside (A : Anchor I k) := ∑ i, premium I A.t i

theorem decompose (A : Anchor I k) : A.L = k*A.t + upside A := rfl

theorem margin_scale (A : Anchor I k) :
    1/(10000*Real.sqrt k) * A.L = 0.2 * A.width * Real.sqrt k := by
  have hk := A.pos
  have he := A.width_sqrt
  apply mul_right_cancel₀ (by positivity : Real.sqrt k ≠ 0)
  rw [mul_right_comm, one_div, mul_inv, mul_assoc (10000:ℝ)⁻¹, inv_mul_cancel₀ (by positivity),
    mul_one]
  linarith only [he]

theorem enough_gain (A : Anchor I k) (g : Gate)
    (h : gamma k * A.L + 0.2 * A.width * Real.sqrt k ≤ g.reward I k) : Wins I k := by
  refine ⟨g, (mul_le_mul_of_nonneg_left (prophet_le_envelope I k A.nonneg)
    (add_nonneg (gamma_pos A.pos).le (by positivity))).trans ?_⟩
  rw [add_mul, margin_scale]
  exact h

/-- Consequences of an anchor falling short of the target. The slack
bound is 0.00014 times the envelope divided by the square root of k. -/
structure Narrow (A : Anchor I k) : Prop where
  two : 2 ≤ k
  pos : 0 < A.width
  small : A.slack ≤ 0.28 * A.width * Real.sqrt k
  gain : (acceptance k univ A.p - gamma k) * upside A ≤ 0.2 * A.width * Real.sqrt k

theorem narrow_of_short (hk : 2 ≤ k)
    (h : A.gate.reward I k < (gamma k + 1/(10000*Real.sqrt k))*prophet I k) : Narrow A := by
  have hu := h.trans_le (mul_le_mul_of_nonneg_left (prophet_le_envelope I k A.nonneg)
    (add_nonneg (gamma_pos A.pos).le (by positivity)))
  rw [add_mul, margin_scale] at hu
  have hw : 0 < A.width := by
    by_contra! he
    have hl : gamma k * A.L ≤ A.gate.reward I k := A.lower
    linarith only [hl,hu,mul_nonpos_of_nonpos_of_nonneg he (Real.sqrt_nonneg k)]
  refine ⟨hk, hw, ?_, by unfold upside; linarith only [A.rank_part,hu]⟩
  have hd := mul_le_mul_of_nonneg_right (gamma_bound hk) A.slack_nn
  have hb := mul_le_mul_of_nonneg_left (show prophet I k ≤ A.L from
    prophet_le_envelope I k A.nonneg) (by positivity : 0 ≤ 1/(10000*Real.sqrt k))
  rw [margin_scale] at hb
  have hl : gamma k * A.L ≤ A.gate.reward I k := A.lower
  unfold Anchor.slack at hd ⊢
  linarith only [hd,hb,hl,h,mul_nonneg hw.le (Real.sqrt_nonneg k)]

theorem free_lower (A : Anchor I k) (hk : 2 ≤ k) : 0.30 ≤ free A := by
  have he := mul_le_mul_of_nonneg_right (eta_bound hk) (Real.sqrt_nonneg k)
  rw [← spare_scale, ← A.spare_mean] at he
  exact (show 0.30 ≤ phi 0.38 by norm_num [phi]).trans
    (shortage_prob A.pos le_rfl (fun i _ ↦ A.mem i) (by norm_num) he)

theorem rank_slack (h : Narrow A) {d : ℝ} (hd : 0 ≤ d)
    (hw : 0.0001 * A.L ≤ d * upside A) :
    Real.sqrt k * (acceptance k univ A.p - gamma k) ≤ d := by
  have hk := A.pos
  have hx : 0 < Real.sqrt k := by positivity
  have hv : 0 < upside A := by
    have hl := A.width_mul
    have hp : 0 < A.L := hl ▸ mul_pos (by positivity) h.pos
    by_contra! he
    linarith only [hw,hp,mul_nonpos_of_nonneg_of_nonpos hd he]
  apply le_of_mul_le_mul_right _ hv
  linarith only [mul_le_mul_of_nonneg_left h.gain hx.le,hw,A.width_sqrt]

/-- A lower bound on overflow with no division by the square root. -/
theorem demand (h : Narrow A) {d : ℝ} (hd : 0 ≤ d) (hw : 0.0001*A.L ≤ d * upside A) :
    eta k * k + eta k - 0.7 * Real.sqrt k - d*((k:ℝ)+1) ≤
      Real.sqrt k * overflow k univ A.p := by
  have hx := Real.sqrt_nonneg k
  have hu := rank_control k (S := univ) fun i _ ↦ A.mem i
  have hr := mul_le_mul_of_nonneg_right (rank_slack h hd hw)
    (show (0:ℝ) ≤ k+1 by positivity)
  have hf := mul_le_mul_of_nonneg_right (free_lower A h.two) hx
  unfold free at hf
  unfold eta
  linarith only [mul_le_mul_of_nonneg_left hu hx,hr,hf]

/-- Vacancy control when at least a tenth of the price scale is premium. -/
theorem free_upper (h : Narrow A) (hw : 0.1*A.L ≤ upside A) :
    free A ≤ 1.001 - eta k + 1/Real.sqrt k := by
  have hk := A.pos
  have hx := Real.sqrt_nonneg k
  have he := demand h (by norm_num : (0:ℝ) ≤ 0.001) (by linarith only [hw])
  have hu : overflow k univ A.p ≤ (1-free A)*Real.sqrt k :=
    overflow_prob (fun i _ ↦ A.mem i) A.mean_le
  have ht := mul_le_mul_of_nonneg_right hu hx
  rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at ht
  have hr : 1/Real.sqrt k*k = Real.sqrt k := by
    calc
      _ = 1/Real.sqrt k * Real.sqrt k ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      _ = _ := by field_simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < k by positivity)
  linarith only [ht, he, hr, eta_bound h.two, hx]

/-- When the cutoff is cheap, the overflow pays for the veto band and
still leaves the stipulated amount for thinning. -/
theorem cheap_overflow (h : Narrow A) (hc : k*A.t ≤ 0.375*A.L) :
    0.036 * Real.sqrt k ≤ overflow k univ A.p := by
  have hk := A.pos
  have he := demand h (by norm_num : (0:ℝ) ≤ 0.00016)
    (by linarith only [hc,decompose A])
  have hx := eta_bound h.two
  have ht := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) k)
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt k by positivity)
  linarith only [he, hx, ht, Real.sq_sqrt (Nat.cast_nonneg k),
    sq_nonneg (0.34384*Real.sqrt k - 0.35)]

end KUnitProphet.Direct
