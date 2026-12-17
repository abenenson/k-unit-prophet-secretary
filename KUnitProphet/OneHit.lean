module

public import KUnitProphet.Collision

/-!
# Integrating the one-hit probability

A fresh sure success in the same bucket contributes an earlier hit at
fraction z with probability z. Its presence turns the weighted one-hit
integral into a difference of two static rank observables.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ} {i : ι}

theorem continuous_scaled (S : Finset ι) (p : ι → ℝ) (f : ℕ → ℝ) :
    Continuous (fun z : ℝ ↦ countMean S (fun j ↦ z * p j) f) := by
  simpa using continuous_affine S (fun _ ↦ 0) p f

private theorem rank_gap (j : ℕ) : rankPay 2 (j+1) - rankPay 1 j ≤ 1/6 := by
  have h (k : ℕ) (m : ℕ) (hm : k ≤ m+1) : rankPay k m = (k : ℝ) / (m+1) := by
    rw [rankPay, min_eq_right ((div_le_one (by positivity)).mpr (by exact_mod_cast hm))]
  rw [h 2 _ (by omega), h 1 _ (by omega)]
  push_cast
  field_simp
  rcases j with _ | _ | j
  · norm_num
  · norm_num
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private theorem one_identity (hi : i ∉ S) (p : ι → ℝ) (z : ℝ) :
    (1-z) * hist S (fun j ↦ z*p j) 1 =
    countMean (insert i S) (fun j ↦ z * Function.update p i 1 j) (vacancy 2) -
      countMean S (fun j ↦ z*p j) (vacancy 1) := by
  have he (j) (hj : j ∈ S) : z * Function.update p i 1 j = z*p j := by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
  have hs : (fun j ↦ vacancy 2 (j+1)) = vacancy 1 := by funext; simp [vacancy]
  have hd : (fun j ↦ if j = 1 then (1 : ℝ) else 0) = fun j ↦ vacancy 2 j - vacancy 1 j := by
    funext j
    rcases j with _ | _ | j <;> simp [vacancy]
  rw [countMean_insert _ hi, hs, countMean_congr he, countMean_congr he,
    Function.update_self, hist, hd, countMean_sub]
  ring

/-- The weighted one-hit probability is at most 1/6, uniformly in the
number of rivals and all their probabilities. The spare label i need
not be eligible in the game. -/
theorem one_hit (hi : i ∉ S) (hp : ∀ j ∈ S, p j ∈ Set.Icc (0 : ℝ) 1) :
    (∫ z in (0 : ℝ)..1, (1-z) * hist S (fun j ↦ z*p j) 1) ≤ 1/6 := by
  let q := Function.update p i 1
  simp_rw [one_identity hi]
  rw [intervalIntegral.integral_sub
    ((continuous_scaled (insert i S) q (vacancy 2)).intervalIntegrable ..)
    ((continuous_scaled S p (vacancy 1)).intervalIntegrable ..),
    integral_vacancy, integral_vacancy]
  change countMean _ q (rankPay 2) - countMean S p (rankPay 1) ≤ _
  have hq (j) (hj : j ∈ S) : q j = p j :=
    Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) ..
  rw [countMean_insert _ hi, show q i = 1 from Function.update_self .., sub_self, zero_mul,
    zero_add, one_mul, countMean_congr hq, ← countMean_sub]
  exact (countMean_mono hp (g := fun _ ↦ 1/6) rank_gap).trans_eq (countMean_const ..)

end KUnitProphet
