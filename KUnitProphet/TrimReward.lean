module

public import KUnitProphet.Thin

/-!
# Thinning when the static cutoff is small

After excluding the tagged high offer and the rival whose probability
changes, every intermediate count retains enough expected overflow.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

theorem capped_le_full {S : Finset (Fin n)} {p : Fin n → ℝ}
    (k : ℕ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    capped k S p ≤ capped k univ p := by
  have he (i) (_ : i ∈ univ) : (if i ∈ S then p i else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    split
    · exact hp i
    · exact ⟨le_rfl, zero_le_one⟩
  have h := capped_mono k (p := fun i ↦ if i ∈ S then p i else 0) he
    (fun i _ ↦ hp i) (fun i _ ↦ by split; exact le_rfl; exact (hp i).1)
  unfold capped at h
  rw [countMean_filter, filter_mem_eq_inter, univ_inter] at h
  exact h

namespace Anchor

variable {k : ℕ} {I : Instance n} {A : Anchor I k}

namespace Trim

variable (T : Trim A)

/-- At every intermediate probability vector, even after removing both
tags, the overflow test for the rank gain is still met. -/
theorem intermediate (hk : 576 ≤ k) (ho : Real.sqrt k/4 ≤ overflow k univ A.p)
    (i j : Fin n) (hj : j ∈ univ.erase i) (q : Fin n → ℝ)
    (hq : ∀ l, q l = prob I T.test l ∨ q l = A.p l) :
    1 / (320 * (k:ℝ)) ≤ countMean ((univ.erase i).erase j) q (drop k) := by
  let S := (univ.erase i).erase j
  have hl (l) : prob I T.test l ≤ q l := by
    rcases hq l with e | e <;> rw [e]
    exact T.prob_le l
  have hu (l) : q l ≤ A.p l := by
    rcases hq l with e | e <;> rw [e]
    exact T.prob_le l
  have hm (l) : q l ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(prob_mem I T.test l).1.trans (hl l), (hu l).trans (A.mem l).2⟩
  have hs : ∑ l ∈ S, q l ≤ k :=
    (sum_le_univ_sum_of_nonneg (fun l ↦ (hm l).1)).trans
      ((sum_le_sum (fun l _ ↦ hu l)).trans A.mean_le)
  apply thinning_gain hk (fun l _ ↦ hm l) hs
  have hc := (capped_le_full (S := S) k hm).trans
    (capped_mono k (fun l _ ↦ hm l) (fun l _ ↦ A.mem l) fun l _ ↦ hu l)
  have h1 := sum_erase_add univ q (mem_univ i)
  have h2 := sum_erase_add _ q hj
  have h3 := sum_le_sum (s := univ) fun l _ ↦ hl l
  have h4 := T.mass
  rw [sum_sub_distrib] at h4
  unfold overflow at ho ⊢
  unfold S at hc
  linarith only [ho, hc, h1, h2, h3, h4, (hm i).2, (hm j).2, large_sqrt hk]

theorem rank_gain (hk : 576 ≤ k) (ho : Real.sqrt k/4 ≤ overflow k univ A.p) (i : Fin n) :
    Real.sqrt k / (16000*k) ≤ acceptance k (univ.erase i) (prob I T.test) -
      acceptance k (univ.erase i) A.p := by
  have hn : 0 < k := by omega
  obtain ⟨q, hq, he⟩ := count_switch (univ.erase i) (prob I T.test) A.p (rankPay k)
  have hd : (fun j ↦ rankPay k (j+1) - rankPay k j) = fun j ↦ (-1 : ℝ)*drop k j := by
    funext j
    unfold drop
    ring
  simp only [hd, countMean_mul] at he
  have hg := sum_le_sum (s := univ.erase i) fun j hj ↦
    mul_le_mul_of_nonneg_left (T.intermediate hk ho i j hj (q j) (hq j))
      (sub_nonneg.mpr (T.prob_le j))
  rw [← sum_mul] at hg
  have hu := mul_le_mul_of_nonneg_right (T.removed i) (show 0 ≤ 1/(320*(k:ℝ)) by positivity)
  have hm : Real.sqrt k / (16000*k) = Real.sqrt k/50 * (1 / (320 * (k:ℝ))) := by
    field_simp
    ring
  simp only [mul_neg, neg_one_mul, sum_neg_distrib] at he
  rw [hm]
  change _ ≤ countMean _ _ (rankPay k) - countMean _ _ (rankPay k)
  linarith only [he, hg, hu]

private theorem tag (hk : 576 ≤ k) (ho : Real.sqrt k/4 ≤ overflow k univ A.p) (i : Fin n) :
    net I 0 (cut A.t A.r) i * acceptance k (univ.erase i) A.p +
      net I 0 T.test i * (Real.sqrt k/(16000*k)) -
      4*A.width*(A.p i - prob I T.test i) ≤
    net I 0 T.test i * acceptance k (univ.erase i) (prob I T.test) := by
  have ha : acceptance k (univ.erase i) A.p ≤ 1 :=
    (countMean_mono (fun j _ ↦ A.mem j) (g := fun _ ↦ 1)
      (fun _ ↦ min_le_left _ _)).trans_eq (countMean_const ..)
  have hn : net I 0 T.test i ≤ net I 0 (cut A.t A.r) i := by
    apply Law.mean_mono
    intro x hx
    exact mul_le_mul_of_nonneg_left (T.upper x) (by simpa using (I i).value_nonneg _ hx)
  linarith only [mul_le_mul_of_nonneg_left (T.rank_gain hk ho i) (net_zero_nn I T.test i),
    T.price_loss i, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hn)]

theorem reward (hk : 576 ≤ k) (ho : Real.sqrt k/4 ≤ overflow k univ A.p) :
    A.gate.reward I k + (∑ i, net I 0 T.test i) * (Real.sqrt k/(16000*k)) -
      4*A.width*(Real.sqrt k/40) ≤ (static T.test).reward I k := by
  have h := sum_le_sum (s := univ) fun i _ ↦ T.tag hk ho i
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, T.mass] at h
  rw [gate, static_reward I k 0, static_reward I k 0, zero_mul, zero_mul, zero_add, zero_add]
  exact h

end Trim

theorem large_upper (A : Anchor I k) (ht : A.Tight) (hk : 576 ≤ k)
    (h : A.t ≤ 2*A.width) : Achieves I k := by
  rcases le_total (overflow k univ A.p) (Real.sqrt k/4) with ho | ho
  · exact A.low_overflow ht hk h ho
  obtain ⟨T⟩ := A.trim_exists ht hk h ho
  have hp := (A.upper_value h).trans (sum_le_sum fun i _ ↦ T.price_lower i)
  have hn := A.pos
  have he : A.L * (Real.sqrt k / (16000*k)) = A.width * Real.sqrt k / 8 := by
    rw [← A.width_mul]
    field_simp
    ring
  have hu := mul_le_mul_of_nonneg_right hp (show 0 ≤ Real.sqrt k/(16000*k) by positivity)
  rw [mul_assoc, he] at hu
  apply A.via_gain ht.two (static T.test)
  refine le_trans ?_ (T.reward hk ho)
  have hl : gamma k * A.L ≤ A.gate.reward I k := A.lower
  linarith only [hl, hu, mul_nonneg A.width_nn (Real.sqrt_nonneg k)]

end Anchor
end KUnitProphet
