module

public import KUnitProphet.FiniteBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bellman interpolation
The two marginal values increase with the number of draws. Thus the
piecewise linear continuation values have decreasing slopes. Over an
arbitrary time interval its right endpoint gives a lower bound on the
increment, which allows a common implicit step for all large horizons.
-/

@[expose] public noncomputable section

namespace KUnitProphet.IID

open Finset

variable (P : Prize)

def excess (d : ℝ) := P.toLaw.mean fun x ↦ max (x-d) 0

def values : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | j+1 =>
    let r := values j
    (r.1+excess P r.1,r.2+excess P (r.2-r.1))

def first (j : ℕ) := (values P j).1
def both (j : ℕ) := (values P j).2

theorem excess_nn (x) : 0 ≤ excess P x := Law.mean_nn _ fun _ _ ↦ le_max_right _ _

theorem excess_anti : Antitone (excess P) :=
  fun _ _ h ↦ Law.mean_mono _ fun _ _ ↦ max_le_max (sub_le_sub_left h _) le_rfl

private theorem gap {a b : ℝ} (h : a ≤ b) : excess P a ≤ excess P b + (b-a) := by
  have e := P.toLaw.mean_mono (f := fun x ↦ max (x-a) 0)
    (g := fun x ↦ max (x-b) 0 + (b-a)) fun x _ ↦
      max_le (by linarith [le_max_left (x-b) 0]) (by linarith [le_max_right (x-b) 0])
  rwa [Law.mean_add, Law.mean_const] at e

theorem step_one (j) : first P (j+1) = first P j + excess P (first P j) := rfl

theorem step_two (j) :
    both P (j+1) = both P j + excess P (both P j-first P j) := rfl

private theorem order (j) : both P j - first P j ≤ first P j := by
  induction j with
  | zero => change (0:ℝ)-0 ≤ 0; norm_num
  | succ j ih =>
    rw [step_one, step_two]
    linarith [gap P ih, excess_nn P (first P j)]

theorem first_mono : Monotone (first P) := monotone_nat_of_le_succ fun j ↦ by
  rw [step_one]
  exact le_add_of_nonneg_right (excess_nn _ _)

theorem diff_mono : Monotone (fun j ↦ both P j - first P j) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [step_two, step_one]
  linarith [excess_anti P (order P j)]

private theorem means_max (x y : ℝ) :
    P.toLaw.mean (fun v ↦ max (v+y) x) = x+excess P (x-y) := by
  have e (v : ℝ) : max (v+y) x = x+max (v-(x-y)) 0 := by
    rw [add_max, add_zero, show x+(v-(x-y)) = v+y by ring]
  simp_rw [e]
  rw [Law.mean_add, Law.mean_const]
  rfl

private theorem eq_dp {n : ℕ} (m : ℕ) (S : Finset (Fin n)) (hS : S.card = m) :
    bellman (fun _ ↦ P) m S 1 = first P m ∧ bellman (fun _ ↦ P) m S 2 = both P m := by
  induction m generalizing S with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    have h (i) (hi : i ∈ S) := ih (S.erase i) (by rw [card_erase_of_mem hi, hS]; omega)
    have hz (T : Finset (Fin n)) : bellman (fun _ ↦ P) m T 0 = 0 := by
      cases m <;> rfl
    have pos : (0:ℝ) < S.card := by rw [hS]; positivity
    constructor
    · rw [step_one]
      change (∑ i ∈ S, P.toLaw.mean (fun v ↦ max (v + bellman (fun _ ↦ P) m (S.erase i) 0)
        (bellman (fun _ ↦ P) m (S.erase i) 1))) / S.card = _
      rw [div_eq_iff pos.ne', mul_comm, ← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro i hi
      rw [(h i hi).1, hz, means_max, sub_zero]
    · rw [step_two]
      change (∑ i ∈ S, P.toLaw.mean (fun v ↦ max (v + bellman (fun _ ↦ P) m (S.erase i) 1)
        (bellman (fun _ ↦ P) m (S.erase i) 2))) / S.card = _
      rw [div_eq_iff pos.ne', mul_comm, ← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro i hi
      rw [(h i hi).1, (h i hi).2, means_max]

theorem online_eq (n : ℕ) : online (fun _ : Fin n ↦ P) 2 = both P n := by
  rw [online_eq_bellman]
  exact (eq_dp P _ _ (by simp)).2

variable {P}

private theorem support (F G : ℕ → ℝ) (step : ∀ i, F (i+1) = F i+G i)
    (dec : Antitone G) (m i : ℕ) :
    F i ≤ F m + ((i:ℝ)-m)*G m := by
  rcases le_total m i with h|h
  · induction i, h using Nat.le_induction with
    | base => simp
    | succ i h ih =>
      rw [step]
      push_cast
      linarith [dec h]
  · induction h using Nat.decreasingInduction with
    | self => simp
    | of_succ i h ih =>
      rw [step] at ih
      push_cast at ih
      linarith [dec (by omega : i ≤ m)]

def interp (F : ℕ → ℝ) (t : ℝ) :=
  let m := ⌊t⌋₊
  F m + (t-m)*(F (m+1)-F m)

theorem at_nat (F : ℕ → ℝ) (m : ℕ) : interp F m = F m := by
  simp [interp]

private theorem supporting (F G : ℕ → ℝ) (step : ∀ i, F (i+1) = F i+G i)
    (dec : Antitone G) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    interp F t ≤ F m + (t-m)*G m := by
  let i := ⌊t⌋₊
  have h : 0 ≤ t-i := sub_nonneg.mpr (Nat.floor_le ht)
  have g : 0 ≤ 1-(t-i) := by linarith [show t < (i:ℝ)+1 from Nat.lt_floor_add_one t]
  have e := add_le_add (mul_le_mul_of_nonneg_left (support F G step dec m i) g)
    (mul_le_mul_of_nonneg_left (support F G step dec m (i+1)) h)
  push_cast at e
  change F i+(t-i)*(F (i+1)-F i) ≤ _
  linarith only [e]

theorem backward (F H : ℕ → ℝ)
    (step : ∀ i, F (i+1) = F i+excess P (F i-H i))
    (inc : Monotone (fun i ↦ F i-H i)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y-x)*excess P (interp F y-interp H y) ≤ interp F y-interp F x := by
  let i := ⌊y⌋₊
  have h : 0 ≤ y-i := sub_nonneg.mpr (Nat.floor_le (hx.trans hxy))
  have e := supporting F _ step ((excess_anti P).comp_monotone inc) i hx
  have hu : F i-H i ≤ interp F y-interp H y := by
    have hm : F i-H i ≤ F (i+1)-H (i+1) := inc (Nat.le_succ i)
    change _ ≤ (F i+(y-i)*(F (i+1)-F i))-(H i+(y-i)*(H (i+1)-H i))
    linarith only [mul_le_mul_of_nonneg_left hm h]
  refine (mul_le_mul_of_nonneg_left (excess_anti P hu) (sub_nonneg.mpr hxy)).trans ?_
  have eq : interp F y = F i + (y-i)*excess P (F i-H i) := by
    change F i+(y-i)*(F (i+1)-F i) = _
    rw [step, add_sub_cancel_left]
  rw [eq]
  linarith only [e]

end KUnitProphet.IID
