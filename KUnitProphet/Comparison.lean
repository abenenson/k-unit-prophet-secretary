module

public import KUnitProphet.Poisson
public import KUnitProphet.Bernoulli
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A direct comparison with the finite Poisson formula

The tangent step bounds the mean of the trials at any prescribed upper point.
A finite extra-trial identity then gives a bound for equal probabilities.
-/

public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}

/-- At the same mean, the Poisson capped expectation is a lower bound
for the capped count of any finite family of independent Bernoulli trials. -/
theorem poissonCap_le_capped (S : Finset ι) (p : ι → ℝ) (k : ℕ)
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) :
    poissonCap k (∑ i ∈ S, p i) ≤ capped k S p := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    have h0 (j : ℕ) : poissonCap j 0 = 0 := by
      cases j with
      | zero => simp [poissonCap]
      | succ j =>
        simp [poissonCap, sum_range_succ', zero_pow]
    simp [h0, capped]
  | @insert i S hi ih =>
    have h := hp i (mem_insert_self _ _)
    have hs := fun j hj ↦ hp j (mem_insert_of_mem hj)
    cases k with
    | zero => simp [poissonCap]
    | succ k =>
      rw [sum_insert hi, add_comm (p i), capped_insert p hi]
      exact (Poisson.tangent k (sum_nonneg fun j hj ↦ (hs j hj).1) h.1).trans
        (add_le_add (mul_le_mul_of_nonneg_left (ih (k+1) hs) (sub_nonneg.mpr h.2))
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (ih k hs)) h.1))

/-- A certified upper point for utilization bounds the sum of the trial probabilities. -/
theorem mean_le_of_capped {k : ℕ} {x : ℝ} (hk : 0 < k)
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x)
    (h : capped k S p ≤ poissonCap k x) : ∑ i ∈ S, p i ≤ x :=
  ((Poisson.strict hk).le_iff_le (sum_nonneg fun i hi ↦ (hp i hi).1) hx).mp
    ((poissonCap_le_capped S p k hp).trans h)

/-- The shifted moment corresponds to distinguishing one of the successes
in a family of one more trial, all with the same probability. -/
theorem extra_trial (S : Finset ι) (r : ℝ) (f : ℕ → ℝ) :
    (S.card + 1 : ℝ) * r * countMean S (fun _ ↦ r) (fun j ↦ f (j+1)) =
      (1-r) * countMean S (fun _ ↦ r) (fun j ↦ j * f j) +
      r * countMean S (fun _ ↦ r) (fun j ↦ (j + 1 : ℝ) * f (j+1)) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    have e (g : ℕ → ℝ) :
        countMean S (fun _ ↦ r) (fun j ↦ (j + 1 : ℝ) * g j) =
        countMean S (fun _ ↦ r) (fun j ↦ j * g j) + countMean S (fun _ ↦ r) g := by
      unfold countMean
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [card_insert_of_notMem hi, countMean_insert _ hi, countMean_insert _ hi,
      countMean_insert _ hi]
    push_cast
    have ha : countMean S (fun _ ↦ r) (fun j ↦ ((j : ℝ) + 1 + 1) * f (j+1+1)) =
        countMean S (fun _ ↦ r) (fun j ↦ ((j : ℝ) + 1) * f (j+1+1)) +
        countMean S (fun _ ↦ r) (fun j ↦ f (j+1+1)) := by
      unfold countMean
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [ha]
    linarith only [congrArg ((1-r) * ·) (ih f),
      congrArg (r * ·) (ih (fun j ↦ f (j+1))),
      congrArg (r*(1-r) * ·) (e (fun j ↦ f (j+1)))]

private theorem rank_cap (k j : ℕ) :
    (j : ℝ) * min 1 ((k : ℝ) / j) = ↑(min k j) := by
  obtain rfl | hj := Nat.eq_zero_or_pos j
  · simp
  have h : (0 : ℝ) < j := by exact_mod_cast hj
  rw [mul_min_of_nonneg _ _ h.le, mul_one, mul_div_cancel₀ _ h.ne', min_comm]
  simp

/-- Finite bound before eliminating the loss of a single trial by padding. -/
theorem equal_bound (k : ℕ) (S : Finset ι) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    capped k S (fun _ ↦ r) ≤
      (S.card + 1 : ℝ) * r * acceptance k S (fun _ ↦ r) := by
  have he := extra_trial S r (fun j ↦ min 1 ((k : ℝ) / j))
  have he' (j : ℕ) : (j + 1 : ℝ) * min 1 ((k : ℝ) / (j + 1 : ℝ)) = ↑(min k (j+1)) := by
    simpa using rank_cap k (j+1)
  simp only [rank_cap, he', Nat.cast_add, Nat.cast_one] at he
  have hm : capped k S (fun _ ↦ r) ≤
      countMean S (fun _ ↦ r) (fun j ↦ ↑(min k (j+1))) :=
    countMean_mono (fun _ _ ↦ hr) fun j ↦ Nat.cast_le.mpr (by omega)
  unfold capped at hm ⊢
  unfold acceptance
  linarith only [he, mul_le_mul_of_nonneg_left hm hr.1]

end KUnitProphet
