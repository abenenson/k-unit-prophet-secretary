module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Monotone dyadic truncation

Round down to the grid of mesh 2⁻ʲ and cap the observation at j.
The resulting maps are measurable and take finitely many values.
-/

@[expose] public noncomputable section

namespace KUnitProphet

namespace General

open Finset MeasureTheory Filter

open scoped Topology

/-- Truncate at j and round down to the nearest multiple of 2⁻ʲ.
The extension to negative inputs has value zero. -/
def roundDown (j : ℕ) (x : ℝ) : ℝ :=
  (min ⌊x * 2 ^ j⌋₊ (j * 2 ^ j) : ℕ) / (2 : ℝ) ^ j

/-- The finite grid of possible offers after rounding. -/
def grid (j : ℕ) : Finset ℝ :=
  (range (j * 2 ^ j + 1)).image fun u : ℕ ↦ (u : ℝ) / 2 ^ j

theorem roundDown_mem (j : ℕ) (x : ℝ) : roundDown j x ∈ grid j :=
  mem_image.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le (min_le_right ⌊x * 2 ^ j⌋₊ _)), rfl⟩

theorem grid_nn (j : ℕ) (x : ℝ) (hx : x ∈ grid j) : 0 ≤ x := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx
  positivity

theorem roundDown_measurable (j : ℕ) : Measurable (roundDown j) := by
  have hm : Measurable (fun i : ℕ ↦ (i : ℝ) / 2 ^ j) := measurable_of_countable _
  exact hm.comp ((measurable_id.mul_const ((2 : ℝ) ^ j)).nat_floor.min
    (measurable_const (a := j * 2 ^ j)))

theorem roundDown_le (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : roundDown j x ≤ x := by
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mpr
  exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))

theorem roundDown_mono {x : ℝ} (hx : 0 ≤ x) : Monotone (fun j ↦ roundDown j x) := by
  apply monotone_nat_of_le_succ
  intro j
  let a := min ⌊x * 2 ^ j⌋₊ (j * 2 ^ j)
  have h₁ : a * 2 ≤ ⌊x * 2 ^ (j + 1)⌋₊ := by
    apply Nat.le_floor
    have he : (a : ℝ) ≤ x * 2 ^ j := (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le (by positivity))
    rw [pow_succ, ← mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right he zero_le_two
  have h₂ : a * 2 ≤ (j + 1) * 2 ^ (j + 1) := by
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right 2 ((min_le_right _ _).trans (Nat.mul_le_mul_right _ (by omega)))
  have he := (Nat.cast_le (α := ℝ)).mpr (le_min h₁ h₂)
  rw [Nat.cast_mul, Nat.cast_ofNat] at he
  unfold roundDown
  conv_rhs =>
    arg 2
    rw [pow_succ]
  rw [← div_div]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right he (by positivity)

/-- Once the cap exceeds a fixed price, only the vanishing grid error remains. -/
theorem roundDown_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun j ↦ roundDown j x) atTop (𝓝 x) := by
  have ht : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ((tendsto_nat_floor_mul_div_atTop hx).comp ht).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with j hj
  have h : ⌊x * 2 ^ j⌋₊ ≤ j * 2 ^ j := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hj (by positivity))
  rw [roundDown, min_eq_left h]
  rfl

end General
end KUnitProphet
