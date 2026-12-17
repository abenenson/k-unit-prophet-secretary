module

public import KUnitProphet.Threshold
public import KUnitProphet.Calibration

/-!
# The static calibration threshold

The cutoff uses a common coin on its atom. The leave-one-out gain is
retained separately for quantitative improvements.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

theorem gamma_lt_one {k : ℕ} (hk : 0 < k) : gamma k < 1 := by
  rw [gamma, sub_lt_self_iff]
  positivity

theorem gamma_pos {k : ℕ} (hk : 0 < k) : 0 < gamma k := by
  have h := Poisson.strict hk (Set.mem_Ici.mpr le_rfl) (Nat.cast_nonneg k) (Nat.cast_pos.mpr hk)
  have he : poissonCap k 0 = 0 := by
    rw [poissonCap, sum_eq_single_of_mem 0 (mem_range.mpr hk)]
    · simp
    · intro j _ hj
      simp [zero_pow hj]
  rw [he, poissonCap_self k] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- Every trial succeeds with probability one. -/
theorem countMean_one {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ℕ → ℝ) :
    countMean S (fun _ ↦ 1) f = f S.card := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    rw [countMean_insert _ hi, card_insert_of_notMem hi, ih, ih]
    ring

theorem prob_all (I : Instance n) : prob I (cut 0 1) = fun _ ↦ 1 := by
  funext i
  refine Eq.trans ?_ ((I i).toLaw.mean_const 1)
  apply Law.mean_congr
  intro x hx
  rw [cut_one, ite_eq_left ((I i).value_nonneg _ hx)]
  rfl

theorem prob_none (I : Instance n) {b : ℝ} (hb : ∀ x ∈ atoms I, x ≤ b) :
    prob I (cut b 0) = fun _ ↦ 0 := by
  funext i
  refine Eq.trans ?_ ((I i).toLaw.mean_const 0)
  apply Law.mean_congr
  intro x hx
  rw [cut_zero, ite_eq_right (hb _ (mem_atoms hx)).not_gt]
  rfl

/-- A calibrated static threshold for independent finite-support laws. -/
structure Anchor (I : Instance n) (k : ℕ) where
  t : ℝ
  r : Coin
  nonneg : 0 ≤ t
  pos : 0 < k
  size : k ≤ n
  cap : capped k univ (prob I (cut t r)) = k * gamma k

theorem anchor_exists (I : Instance n) {k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    Nonempty (Anchor I k) := by
  let S := insert 0 (atoms I)
  let b := S.max' ⟨0, mem_insert_self ..⟩
  have hb : 0 ≤ b := le_max' S 0 (mem_insert_self ..)
  have h (x) (hx : x ∈ atoms I) : x ≤ b := le_max' S x (mem_insert_of_mem hx)
  have h₀ : k * gamma k ≤ capped k univ (prob I (cut 0 1)) := by
    rw [prob_all, capped, countMean_one, card_univ, Fintype.card_fin, min_eq_left hn]
    exact mul_le_of_le_one_right (by positivity) (gamma_lt_one hk).le
  have h₁ : capped k univ (prob I (cut b 0)) ≤ k * gamma k := by
    rw [prob_none I h, capped, countMean_zero (fun _ _ ↦ rfl), _root_.min_zero, Nat.cast_zero]
    exact mul_nonneg (by positivity) (gamma_pos hk).le
  obtain ⟨t, ht, r, hc⟩ := sweep I (capped k univ) (continuous_countMean _ _) hb h₀ h₁
  exact ⟨t, r, ht.1, hk, hn, hc⟩

/-- The benefit of dropping a particular rival from the rank observable. -/
theorem acceptance_erase {ι : Type} [DecidableEq ι] (k : ℕ) {S : Finset ι}
    (p : ι → ℝ) {i : ι} (hi : i ∈ S) :
    acceptance k (S.erase i) p =
      acceptance k S p + p i * countMean (S.erase i) p (drop k) := by
  change countMean _ _ (rankPay k) = countMean _ _ (rankPay k) + _
  have he := countMean_step p (notMem_erase i S) (rankPay k)
  rw [insert_erase hi, countMean_sub] at he
  rw [he, show drop k = fun j ↦ rankPay k j - rankPay k (j+1) from rfl, countMean_sub]
  ring

namespace Anchor

variable {I : Instance n} {k : ℕ} (A : Anchor I k)

/-- Static eligibility probabilities. -/
abbrev p := prob I (cut A.t A.r)

theorem mem (i : Fin n) : A.p i ∈ Set.Icc (0 : ℝ) 1 := prob_mem I _ i

theorem mean_le : ∑ i, A.p i ≤ k :=
  (calibration_gamma univ A.p k A.pos (fun i _ ↦ A.mem i) A.cap).1

theorem rank : gamma k ≤ acceptance k univ A.p :=
  (calibration_gamma univ A.p k A.pos (fun i _ ↦ A.mem i) A.cap).2

theorem rank_erase (i : Fin n) : gamma k ≤ acceptance k (univ.erase i) A.p := by
  rw [acceptance_erase _ _ (mem_univ i)]
  exact A.rank.trans (le_add_of_nonneg_right
    (mul_nonneg (A.mem i).1 (countMean_nn (fun j _ ↦ A.mem j) (drop_nn k))))

end Anchor

end KUnitProphet
