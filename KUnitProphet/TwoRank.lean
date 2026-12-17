module

public import KUnitProphet.TwoConstants
public import KUnitProphet.Overflow

/-!
# A quantitative leave-one-out advantage for two slots

A linear minorant of the rank drop on the positive integers suffices,
together with a product estimate on the zero-count probability.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

private theorem linear_drop (j : ℕ) :
    (3/10 : ℝ) * (1 - if j = 0 then 1 else 0) - (1/15 : ℝ) * j ≤ drop 2 j := by
  rcases j with _ | _ | _ | _ | _ | j
  · norm_num [drop, rankPay]
  · norm_num [drop, rankPay]
  · norm_num [drop, rankPay]
  · norm_num [drop, rankPay]
  · norm_num [drop, rankPay]
  refine le_trans ?_ (drop_nn ..)
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem zero_count {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) :
    (1 + ∑ i ∈ S, p i) * hist S p 0 ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [hist]
  | @insert i S hi ih =>
    have hs := fun j hj ↦ hp j (mem_insert_of_mem hj)
    have hx := (hp i (mem_insert_self ..)).1
    rw [hist_insert_zero hi, sum_insert hi]
    have he : 0 ≤ p i * ((∑ j ∈ S, p j) + p i) :=
      mul_nonneg hx (add_nonneg (sum_nonneg fun j hj ↦ (hs j hj).1) hx)
    linarith only [ih hs, mul_nonneg he (hist_nn hs 0)]

private theorem drop_bound {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hl : 458/1000 ≤ ∑ i ∈ S, p i) (hu : ∑ i ∈ S, p i ≤ 2) :
    1/16 ≤ countMean S p (drop 2) := by
  have h := countMean_mono hp linear_drop
  rw [countMean_sub, countMean_mul, countMean_mul, countMean_id, countMean_sub,
    countMean_const] at h
  refine le_trans ?_ h
  let q := ∑ i ∈ S, p i
  change 1/16 ≤ 3/10 * (1 - hist S p 0) - 1/15*q
  apply (mul_le_mul_iff_right₀ (show 0 < 1+q by unfold q; linarith)).mp
  unfold q
  linarith only [zero_count hp, hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

namespace Anchor

variable {I : Instance n} (A : Anchor I 2)

/-- Excluding a label from the rival count gains at least one sixteenth of its
eligibility probability at the two-slot anchor. -/
theorem two_rank (i : Fin n) :
    gamma 2 + A.p i / 16 ≤ acceptance 2 (univ.erase i) A.p := by
  have he := sum_erase_add univ A.p (mem_univ i)
  have hu := A.mean_le
  have hl := overflow_nn 2 (S := univ) fun j _ ↦ A.mem j
  unfold overflow p at hl
  rw [A.cap] at hl
  change 0 ≤ (∑ j, A.p j) - _ at hl
  norm_num at hu hl
  have h := drop_bound (S := univ.erase i) (p := A.p) (fun j _ ↦ A.mem j)
    (by linarith only [hl, he, (A.mem i).2, Two.gamma_bounds.1])
    (by linarith only [hu, he, (A.mem i).1])
  rw [acceptance_erase _ _ (mem_univ i)]
  exact add_le_add A.rank (by linarith only [mul_le_mul_of_nonneg_left h (A.mem i).1])

/-- Weighted advantage on premium offers. -/
def bonus := ∑ i, A.p i * premium I A.t i

theorem bonus_nn : 0 ≤ A.bonus :=
  sum_nonneg fun i _ ↦ mul_nonneg (A.mem i).1 (premium_nn ..)

theorem two_lower : gamma 2 * envelope I 2 A.t + A.bonus / 16 ≤ A.gate.reward I 2 := by
  have h := sum_le_sum (s := univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (A.two_rank i) (premium_nn I A.t i)
  rw [A.payoff, envelope, bonus]
  simp only [mul_add, sum_add_distrib, ← sum_mul,
    mul_comm (premium ..) (A.p _), div_eq_mul_inv, ← mul_assoc] at h
  linarith only [h]

end Anchor

end KUnitProphet
