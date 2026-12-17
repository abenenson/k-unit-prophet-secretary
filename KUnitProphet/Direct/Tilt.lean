module

public import KUnitProphet.Direct.Clock
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential bound for a Bernoulli suffix

Markov's inequality with one fixed tilt for each capacity. An explicit
four-term bound at half the argument controls the exponential remainder.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

open Real

theorem count_exp (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    countMean S p (fun j ↦ exp (z*j)) ≤ exp ((∑ i ∈ S, p i) * (exp z - 1)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have ht := fun l hl ↦ hp l (mem_insert_of_mem hl)
    have he (j : ℕ) : exp (z*↑(j+1)) = exp z * exp (z*j) := by
      push_cast
      rw [← exp_add]
      ring_nf
    rw [countMean_insert _ hi, sum_insert hi, add_mul, exp_add]
    simp only [he, countMean_mul]
    have hn := countMean_nn ht (fun j ↦ (exp_pos (z*(j:ℕ))).le)
    refine le_trans ?_ (mul_le_mul (add_one_le_exp _) (ih ht) hn (exp_pos _).le)
    exact le_of_eq (by ring)

theorem chernoff (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) {z : ℝ} (hz : 0 ≤ z) {t : ℝ}
    {B : ℕ} (ht : ⌊t⌋₊ = B) :
    countMean S p (fun j ↦ bit (B < j)) ≤
      exp ((∑ i ∈ S, p i) * (exp z - 1) - z*t) := by
  subst B
  have he (j : ℕ) : bit (⌊t⌋₊ < j) ≤ exp (-(z*t)) * exp (z*j) := by
    rw [← exp_add]
    by_cases h : ⌊t⌋₊ < j
    · have hj := (Nat.lt_floor_add_one t).le.trans
        (show (↑⌊t⌋₊:ℝ) + 1 ≤ j by exact_mod_cast h)
      rw [bit_true h, one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hj hz]
    · rw [bit_false h]
      exact (exp_pos _).le
  have hu := countMean_mono hp he
  rw [countMean_mul] at hu
  rw [sub_eq_neg_add, exp_add]
  exact hu.trans (mul_le_mul_of_nonneg_left (count_exp hp z) (exp_pos _).le)

theorem exp_small {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 0.75) :
    exp (y+y) ≤ 1 + 2*y + 32/9 * y^2 := by
  have h₃ := mul_le_mul_of_nonneg_right hy' (sq_nonneg y)
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hy' 2) (sq_nonneg y)
  have he : exp y ≤ 1+y+0.66*y^2 := by
    refine (exp_bound' hy (by linarith) (by decide : 0 < 4)).trans ?_
    norm_num [sum_range_succ, Nat.factorial]
    linarith only [h₃,h₄,sq_nonneg y]
  rw [exp_add, ← sq]
  refine (pow_le_pow_left₀ (exp_pos y).le he 2).trans ?_
  linarith only [h₃,h₄,sq_nonneg y]

theorem exp_tilt {x : ℝ} (hx : 16 ≤ x) :
    exp (24/x) - 1 ≤ 24/x + 512/x^2 := by
  have hx' : 0 < x := by linarith
  have he := exp_small (y := 12/x) (by positivity) ((div_le_iff₀ hx').mpr (by linarith))
  rw [show 12/x+12/x = 24/x by ring] at he
  refine sub_le_iff_le_add.mpr (he.trans_eq ?_)
  ring

theorem exp_cut : exp (-4.587) ≤ 0.0104 := by
  have ht : (2.718:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have he : (2.718:ℝ)^4 ≤ exp 4 := by
    simpa using (pow_le_pow_left₀ (by norm_num) ht 4).trans_eq (exp_nat_mul 1 4).symm
  have hu := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.58) 4
  norm_num [sum_range_succ, Nat.factorial] at hu
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have ha := mul_le_mul he hu (by norm_num) (exp_pos _).le
  rw [← exp_add] at ha
  linarith only [ha, exp_le_exp.mpr (by norm_num : (4:ℝ)+0.58 ≤ 4.587)]

theorem tilt_bound {x w μ : ℝ} (hx : 16 ≤ x) (hw₀ : 0 ≤ w) (hw : w ≤ duration)
    (hm : μ ≤ w*(x^2+1)) :
    μ * (exp (24/x) - 1) - 24/x * (w*x^2+0.32*x) ≤ -4.587 := by
  have hx' : 0 < x := by linarith
  have hu : 0 ≤ exp (24/x) - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  have hs := mul_le_mul_of_nonneg_right hw (show 0 ≤ 24/x + (x^2+1)*(512/x^2) by positivity)
  have hd : 24/x + (x^2+1)*(512/x^2) ≤ 24/16 + 514 := by
    refine add_le_add (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx) ?_
    field_simp
    nlinarith only [hx]
  calc
    _ ≤ w*(x^2+1) * (24/x + 512/x^2) - 24/x * (w*x^2+0.32*x) := by
      exact sub_le_sub (mul_le_mul hm (exp_tilt hx) hu (by positivity)) le_rfl
    _ = w*(24/x + (x^2+1)*(512/x^2)) - 24*0.32 := by field_simp; ring
    _ ≤ _ := by
      have hh := hs.trans (mul_le_mul_of_nonneg_left hd duration_pos.le)
      norm_num [duration] at hh
      linarith only [hh]

end KUnitProphet.Direct
