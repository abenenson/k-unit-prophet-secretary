module

public import KUnitProphet.Scale
public import KUnitProphet.High

/-!
# Premium above the band and supply of fillers

The same width works for both sides of the capacity switch.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

theorem overflow_mono {ι : Type} [DecidableEq ι] {S : Finset ι} {p q : ι → ℝ}
    (k : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ i ∈ S, q i ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ i ∈ S, p i ≤ q i) :
    overflow k S p ≤ overflow k S q := by
  rw [overflow_eq, overflow_eq]
  apply count_increase hp hq hle
  intro j
  push_cast
  rcases le_or_gt (k : ℝ) j with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    linarith
  · rw [min_eq_right h.le]
    linarith [min_le_right (k : ℝ) (j+1)]

theorem net_zero_nn (I : Instance n) (a : ℝ → Coin) (i : Fin n) : 0 ≤ net I 0 a i := by
  apply Law.mean_nn
  intro x hx
  exact mul_nonneg (sub_nonneg.mpr (by simpa using (I i).value_nonneg x hx)) (a x).property.1

theorem cut_order {a b : ℝ} (h : a < b) (r s : Coin) (x : ℝ) :
    (cut b s x : ℝ) ≤ cut a r x := by
  rcases lt_or_ge x b with e | e
  · rw [cut_below _ e]
    exact (cut a r x).property.1
  · rw [cut_above _ (h.trans_le e)]
    exact (cut b s x).property.2

namespace Anchor

variable {k : ℕ} {I : Instance n} (A : Anchor I k)

/-- Strict high-only test used when the calibrated cutoff is small. -/
abbrev upper := cut (4*A.width) 0

/-- Test including all offers within one width below the calibrated price. -/
abbrev lowerTest := cut (A.t-A.width) 1

/-- Expected count of noneligible offers in the filler band. -/
def supply := ∑ i, (prob I A.lowerTest i - A.p i)

theorem upper_le (ht : A.Tight) (h : A.t ≤ 2*A.width) (i : Fin n) :
    prob I A.upper i ≤ A.p i :=
  prob_mono I (cut_order (by linarith [A.width_pos ht] : A.t < 4*A.width) A.r 0) i

theorem lower_ge (ht : A.Tight) (i : Fin n) : A.p i ≤ prob I A.lowerTest i :=
  prob_mono I (cut_order (sub_lt_self _ (A.width_pos ht)) 1 A.r) i

/-- Total price mass counted by the anchor. -/
theorem price_eq (i : Fin n) :
    net I 0 (cut A.t A.r) i = A.t * A.p i + premium I A.t i := by
  rw [← net_cut I A.t A.r i]
  unfold p prob net
  rw [← Law.mean_mul, ← Law.mean_add]
  apply Law.mean_congr
  intro x _
  ring

theorem price_le : (∑ i, net I 0 (cut A.t A.r) i) ≤ A.L := by
  simp only [A.price_eq, sum_add_distrib, ← mul_sum, L, envelope]
  rw [mul_comm A.t]
  exact add_le_add (mul_le_mul_of_nonneg_right A.mean_le A.nonneg) le_rfl

theorem upper_value (h : A.t ≤ 2*A.width) :
    499/500 * A.L ≤ ∑ i, net I 0 A.upper i := by
  have he (i) : premium I (4*A.width) i ≤ net I 0 A.upper i := by
    rw [← net_cut I _ 0]
    apply Law.mean_mono
    intro x _
    exact mul_le_mul_of_nonneg_right (by linarith [A.width_nn]) (A.upper x).property.1
  have ha (i) : premium I A.t i ≤ premium I (4*A.width) i + (4*A.width - A.t)*A.p i := by
    unfold p prob premium
    rw [← Law.mean_mul, ← Law.mean_add]
    refine Law.mean_mono _ fun x _ ↦ ?_
    by_cases hxt : A.t < x
    · rw [cut_above _ hxt, max_eq_left (sub_nonneg.mpr hxt.le)]
      change x-A.t ≤ _ + (4*A.width-A.t)*1
      linarith [le_max_left (x-4*A.width) 0]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hxt))]
      exact add_nonneg (le_max_right _ _) (mul_nonneg (by linarith [A.width_nn])
        (cut A.t A.r x).property.1)
  have hs := sum_le_sum (s := univ) fun i _ ↦ ha i
  rw [sum_add_distrib, ← mul_sum] at hs
  have hle := mul_le_mul_of_nonneg_left A.mean_le
    (show 0 ≤ 4*A.width-A.t by linarith [A.width_nn])
  have hu := sum_le_sum (s := univ) fun i _ ↦ he i
  have hmul := A.width_mul
  unfold L envelope at *
  linarith only [hs, hle, hu, hmul]

/-- Few high-only successes can overflow if the envelope nearly equals the prophet. -/
theorem upper_overflow (ht : A.Tight) (h : A.t ≤ 2*A.width) :
    overflow k univ (prob I A.upper) ≤ Real.sqrt k / 10000 := by
  let g (x : ℝ) := max (x-A.t) 0 - A.width*A.upper x
  have hg (x) : 0 ≤ g x := by
    unfold g upper
    rw [cut_zero]
    split
    · change 0 ≤ _ - A.width * 1
      linarith [le_max_left (x-A.t) 0, A.width_nn]
    · change 0 ≤ _ - A.width * 0
      simp
  have hx (x : ℝ) : x ≤ A.t + A.width * A.upper x + 0*A.upper x + g x := by
    unfold g
    linarith [le_max_left (x-A.t) 0]
  have he := prophet_residual I k A.nonneg A.width_nn le_rfl A.upper A.upper g hg hx
  have hm (i) : (I i).toLaw.mean g = premium I A.t i - A.width * prob I A.upper i := by
    unfold g
    rw [Law.mean_sub, Law.mean_mul]
    rfl
  simp only [hm, sum_sub_distrib, ← mul_sum] at he
  have hs := ht.small
  unfold slack L envelope at hs
  apply (mul_le_mul_iff_right₀ (A.width_pos ht)).mp
  unfold overflow
  linarith only [he, hs]

/-- If the anchor cutoff is large, many offers lie just below eligibility. -/
theorem supply_lower (ht : A.Tight) (h : 2*A.width ≤ A.t) :
    Real.sqrt k / 3 ≤ A.supply := by
  have hv : 0 ≤ A.t - A.width := by linarith [A.width_nn]
  have hx (x : ℝ) : x ≤ A.t-A.width + A.width*A.lowerTest x +
      0*A.lowerTest x + max (x-A.t) 0 := by
    unfold lowerTest
    rw [cut_one, zero_mul, add_zero]
    split
    · change x ≤ A.t-A.width + A.width*1 + _
      linarith [le_max_left (x-A.t) 0]
    · change x ≤ A.t-A.width + A.width*0 + _
      linarith [le_max_right (x-A.t) 0]
  have he := prophet_components I k hv A.width_nn le_rfl A.lowerTest A.lowerTest hx
  have hs := ht.small
  unfold slack L envelope at hs
  have hc : (k : ℝ) - capped k univ (prob I A.lowerTest) ≤ Real.sqrt k / 10000 := by
    apply (mul_le_mul_iff_right₀ (A.width_pos ht)).mp
    linarith only [he, hs]
  have hm := overflow_mono k (S := univ) (fun i _ ↦ A.mem i)
    (fun i _ ↦ prob_mem I A.lowerTest i) (fun i _ ↦ A.lower_ge ht i)
  rw [overflow, overflow, A.cap] at hm
  have hg := mul_le_mul_of_nonneg_right (gap_scaled ht.two) (Real.sqrt_nonneg k)
  rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hg
  rw [supply, sum_sub_distrib]
  linarith only [hg, hc, hm, Real.sqrt_nonneg k]

end Anchor
end KUnitProphet
