module

public import KUnitProphet.CutBand

/-!
# Discount from finite rank and overflow

An affine bound on the rank shortfall gives the high-only gate at
small capacities and the low-overflow case at large capacities.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

variable {k : ℕ} {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

private theorem rank_discount (k j : ℕ) :
    k * (1 - rankPay k j) ≤ (1/((k:ℝ)+1)) * ↑(min k j) + (j - (↑(min k j) : ℝ)) := by
  rcases lt_or_ge j k with h | h
  · rw [rankPay_one h, min_eq_right h.le, sub_self, mul_zero, sub_self, add_zero]
    positivity
  have hn : (k : ℝ) ≤ j := by exact_mod_cast h
  rw [min_eq_left h, rankPay, min_eq_right ((div_le_one (by positivity)).mpr (by linarith))]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hn) (show
    0 ≤ ((k : ℝ)+1) * ((j : ℝ)+1) - k^2 by nlinarith [Nat.cast_nonneg (α := ℝ) k])]

theorem acceptance_discount (k : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) :
    k * (1-acceptance k S p) ≤ 1/((k : ℝ)+1)*capped k S p + overflow k S p := by
  have h := countMean_mono hp (rank_discount k)
  rw [countMean_mul, countMean_sub, countMean_const, countMean_add, countMean_mul,
    ← overflow_eq] at h
  exact h

theorem erase_rank_le (k : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) {i : ι}
    (hi : i ∈ S) : acceptance k S p ≤ acceptance k (S.erase i) p := by
  rw [acceptance_erase _ _ hi]
  exact le_add_of_nonneg_right (mul_nonneg (hp i hi).1
    (countMean_nn (fun j hj ↦ hp j (mem_of_mem_erase hj)) (drop_nn k)))

theorem static_gross (I : Instance n) (k : ℕ) (a : ℝ → Coin) :
    acceptance k univ (prob I a) * (∑ i, net I 0 a i) ≤ (static a).reward I k := by
  rw [static_reward I k 0, zero_mul, zero_add, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (erase_rank_le k (fun j _ ↦ prob_mem I a j) (mem_univ i))
    (net_zero_nn ..)

namespace Anchor

variable {I : Instance n} (A : Anchor I k)

theorem short_upper (ht : A.Tight) (hs : k < 576) (h : A.t ≤ 2*A.width) : Achieves I k := by
  have hg := gamma_pos A.pos
  have hn := sqrt_ge_one ht.two
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast A.pos
  have hl : Real.sqrt k ≤ k := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg k)]
  have hc := capped_mono k (S := univ) (fun i _ ↦ prob_mem I A.upper i)
    (fun i _ ↦ A.mem i) (fun i _ ↦ A.upper_le ht h i)
  rw [A.cap] at hc
  have he := acceptance_discount k (S := univ) fun i _ ↦ prob_mem I A.upper i
  have hd := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1/((k : ℝ)+1) by positivity)
  have hu := mul_le_mul_of_nonneg_left (short_margin ht.two hs) (Nat.cast_nonneg (α := ℝ) k)
  simp only [div_eq_mul_inv] at hu hd he
  have ha : gamma k + 4/1000 ≤ acceptance k univ (prob I A.upper) := by
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr A.pos : (0:ℝ) < k)).mp
    linarith only [hl, hk, he, hd, hu, A.upper_overflow ht h]
  have hx := mul_le_mul ha (A.upper_value h) (mul_nonneg (by norm_num) A.L_nn)
    (by linarith)
  apply A.via_relative ht.two (static A.upper)
  refine le_trans ?_ (hx.trans (static_gross I k A.upper))
  have hv : A.L / (10^12 * Real.sqrt k) ≤ A.L / 10000 :=
    div_le_div_of_nonneg_left A.L_nn (by norm_num) (by linarith)
  linarith only [hv, mul_le_mul_of_nonneg_right (gamma_lt_one A.pos).le A.L_nn, A.L_nn]

theorem large_sqrt (hk : 576 ≤ k) : 24 ≤ Real.sqrt k := by
  have he : (576 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg k), Real.sqrt_nonneg k]

theorem rank_part : gamma k*A.L +
    (acceptance k univ A.p - gamma k) * (∑ i, premium I A.t i) ≤ A.gate.reward I k := by
  rw [A.payoff, L, envelope]
  have he := sum_le_sum (s := univ) fun i _ ↦ mul_le_mul_of_nonneg_left
    (erase_rank_le k (fun j _ ↦ A.mem j) (mem_univ i)) (premium_nn I A.t i)
  rw [← sum_mul] at he
  linarith only [he]

theorem low_overflow (ht : A.Tight) (hk : 576 ≤ k) (h : A.t ≤ 2*A.width)
    (ho : overflow k univ A.p ≤ Real.sqrt k / 4) : Achieves I k := by
  have hx := large_sqrt hk
  have he := acceptance_discount k (S := univ) fun i _ ↦ A.mem i
  rw [A.cap] at he
  have hg := mul_le_mul_of_nonneg_right (gap_scaled ht.two) (Real.sqrt_nonneg k)
  rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hg
  have hd : 1/((k : ℝ)+1) * (k*gamma k) ≤ 1 := by
    rw [one_div, inv_mul_eq_div, div_le_one (by positivity)]
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) k) (gamma_lt_one A.pos).le]
  have hr : 1/20 ≤ (acceptance k univ A.p - gamma k) * Real.sqrt k := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < Real.sqrt k by linarith)).mp
    rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [hg, he, hx, hd, ho]
  have hp : A.L / 2 ≤ ∑ i, premium I A.t i := by
    have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)
    have hw := A.width_mul
    have hl := A.L_nn
    unfold L envelope at hw hl ⊢
    linarith only [h1, hw, hl]
  apply A.via_relative ht.two A.gate
  refine (add_le_add le_rfl ?_).trans A.rank_part
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul hr hp (half_pos ht.pos).le (by linarith), ht.pos]

end Anchor
end KUnitProphet
