module

public import KUnitProphet.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shape of finite Bernoulli count laws

The cross-product inequality is maintained under convolution even for deterministic
trials. It avoids division by a histogram entry.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

/-- Mass at an exact count, padded by zero beyond the number of labels. -/
def hist (S : Finset ι) (p : ι → ℝ) (j : ℕ) :=
  countMean S p fun d ↦ if d = j then 1 else 0

theorem hist_nn (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    0 ≤ hist S p j := by
  rw [← countMean_const S p 0]
  exact countMean_mono hp (fun d ↦ by split <;> simp)

theorem hist_zero (p : ι → ℝ) {j : ℕ} (hj : S.card < j) : hist S p j = 0 := by
  refine sum_eq_zero fun T ht ↦ ?_
  have hn := (card_le_card (mem_powerset.mp ht)).trans_lt hj
  simp [hn.ne]

/-- Sum by count, with any sufficient cutoff. -/
theorem countMean_hist (S : Finset ι) (p : ι → ℝ) {m : ℕ} (hm : S.card < m)
    (f : ℕ → ℝ) : countMean S p f = ∑ j ∈ range m, hist S p j * f j := by
  unfold hist countMean
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T ht ↦ ?_
  have hn := (card_le_card (mem_powerset.mp ht)).trans_lt hm
  simp [mul_ite, ite_mul, hn]

theorem hist_insert_zero {a : ι} (ha : a ∉ S) (p : ι → ℝ) :
    hist (insert a S) p 0 = (1-p a)*hist S p 0 := by
  rw [hist, countMean_insert _ ha]
  simp [hist]

theorem hist_insert_succ {a : ι} (ha : a ∉ S) (p : ι → ℝ) (i : ℕ) :
    hist (insert a S) p (i+1) = (1-p a)*hist S p (i+1) + p a * hist S p i := by
  rw [hist, countMean_insert _ ha]
  simp [hist]

/-- Moving two indices inwards preserves or increases the product of their masses. -/
theorem hist_shape (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) (i j : ℕ) (hij : i ≤ j) :
    hist S p i * hist S p (j+1) ≤ hist S p (i+1) * hist S p j := by
  induction S using Finset.induction_on generalizing i j with
  | empty => simp [hist]
  | @insert a S ha ih =>
    have hs := fun t ht ↦ hp t (mem_insert_of_mem ht)
    have he : 0 ≤ 1 - p a := sub_nonneg.mpr (hp a (mem_insert_self _ _)).2
    have hr := (hp a (mem_insert_self _ _)).1
    specialize ih hs
    cases i with
    | zero =>
      have hj : (1 - p a) * hist S p j ≤ hist (insert a S) p j := by
        cases j with
        | zero => exact (hist_insert_zero ha p).ge
        | succ j =>
          rw [hist_insert_succ ha]
          exact le_add_of_nonneg_right (mul_nonneg hr (hist_nn hs _))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (hist_nn hp 1))
      rw [hist_insert_zero ha, hist_insert_succ ha, hist_insert_succ ha]
      linarith only [mul_le_mul_of_nonneg_left (ih 0 j (Nat.zero_le _)) (sq_nonneg (1-p a))]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have hmix : hist S p i * hist S p (j+2) ≤ hist S p (i+2) * hist S p j := by
          obtain rfl | h := (Nat.le_of_succ_le_succ hij).eq_or_lt
          · rw [mul_comm]
          · exact (ih i (j+1) (by omega)).trans (ih (i+1) j h)
        rw [hist_insert_succ ha, hist_insert_succ ha, hist_insert_succ ha, hist_insert_succ ha]
        linarith only [mul_le_mul_of_nonneg_left (ih _ _ hij) (sq_nonneg (1-p a)),
          mul_le_mul_of_nonneg_left (ih i j (by omega)) (sq_nonneg (p a)),
          mul_le_mul_of_nonneg_left hmix (mul_nonneg he hr)]

end KUnitProphet
