module

public import KUnitProphet.IID.Comparison
public import KUnitProphet.IID.Aggregate
import Mathlib.Tactic.Positivity

/-! # Two choices from identical finite-support laws -/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

namespace IID

private theorem fit (P : Prize) (n : ℕ) (hn : 2 ≤ n) :
    (5/6:ℝ)*prophet (fun _ : Fin n ↦ P) 2 ≤ online (fun _ : Fin n ↦ P) 2 := by
  let m := min n 150
  let one := plot n m (first P)
  let two := plot n m (both P)
  let D := (range (duration m+1)).image one ∪
    (range (duration m+1)).image (fun i ↦ two i-one i)
  obtain ⟨L,hl,hb,hc⟩ := aggregate P n hn D
  have zero : L (fun _ ↦ 0) = 0 := by
    have he : (fun _ : ℕ ↦ (0:ℝ)) = 0 := by ext; simp
    rw [he, map_zero]
  have inc : Monotone (fun i ↦ first P i-(0:ℝ)) := by simpa using first_mono P
  have step (i) : first P (i+1) = first P i+excess P (first P i-0) := by
    rw [sub_zero, step_one]
  have cost (j) (hj : j < duration m) : stage m j ∈ range (duration m+1) := by
    rw [mem_range, stage]
    split <;> omega
  have first_le (j) (hj : j ≤ duration m) : price L (leftRow m) j ≤ unit*one j := by
    induction j with
    | zero =>
      have e : price L (leftRow m) 0 = 0 := by
        simpa only [price, leftRow, rows, Nat.cast_zero] using zero
      rw [e]
      simp [one, plot, interp, first, values]
    | succ j ih =>
      apply advance hl hn (m := m) rfl step inc (first_row m j) (fun h ↦ (clipped m j h).1)
        _ (ih (by omega))
      · have e : price L emptyRow (stage m j) = 0 := by
          simpa only [price, emptyRow, Nat.cast_zero] using zero
        rw [e]
        simp [plot, interp]
      · refine hc _ _ ?_ (margin_nn (first P) (fun _ ↦ 0) rfl inc _ _ _)
        simp only [show plot n m (fun _ ↦ 0) (stage m j) = 0 by simp [plot, interp], sub_zero]
        exact mem_union_left _ (mem_image_of_mem one (cost j hj))
  have both_le (j) (hj : j ≤ duration m) : price L (rightRow m) j ≤ unit*two j := by
    induction j with
    | zero =>
      have e : price L (rightRow m) 0 = 0 := by
        simpa only [price, rightRow, rows, Nat.cast_zero] using zero
      rw [e]
      simp [two, plot, interp, both, values]
    | succ j ih =>
      have h := cost j hj
      refine advance hl hn (m := m) rfl (step_two P) (diff_mono P) (second_row m j)
        (fun he ↦ (clipped m j he).2) ?_ (ih (by omega))
        (first_le _ (Nat.le_of_lt_succ (mem_range.mp h)))
      exact hc _ _ (mem_union_right _ (mem_image_of_mem _ h))
        (margin_nn (both P) (first P) rfl (diff_mono P) _ _ _)
  have h := both_le _ le_rfl
  unfold two at h
  rw [finish hn (show m = min n 150 from rfl)] at h
  change L (result (min n 150)) ≤ unit*both P n at h
  rw [online_eq]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < unit by norm_num [unit])
  linarith only [h,hb]

end IID

/-- With two slots and any finite number of draws from a common
nonnegative finite-support law, the optimal expected reward is at least
five sixths of the expected sum of the two largest draws. -/
theorem iid_two_slot (n : ℕ) (P : Prize) :
    (5/6:ℝ)*prophet (fun _ : Fin n ↦ P) 2 ≤ online (fun _ : Fin n ↦ P) 2 := by
  rcases le_total n 2 with hn|hn
  · rw [online_of_capacity _ _ hn]
    exact mul_le_of_le_one_left (prophet_nn ..) (by norm_num)
  · exact IID.fit P n hn

end KUnitProphet
