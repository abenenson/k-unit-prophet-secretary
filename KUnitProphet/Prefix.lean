module

public import KUnitProphet.OrderDate
public import KUnitProphet.Slope

/-!
# Reward of a prefix of eligible arrivals

A price and an eligibility probability are attached to each label. The
first k successes pay, even though their potential successors may also qualify.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- If each trial fails almost surely, only the value at zero contributes. -/
theorem countMean_zero {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ S, p i = 0) (f : ℕ → ℝ) : countMean S p f = f 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [countMean_insert _ hi, hp _ (mem_insert_self ..), ih (fun j hj ↦ hp j (mem_insert_of_mem hj))]
    ring

/-- Expected price of the first k qualifying arrivals in a given list. -/
def prefixPay (x p : Fin n → ℝ) : List (Fin n) → ℕ → ℝ
  | [], _ => 0
  | _ :: _, 0 => 0
  | i :: l, k+1 => p i * (x i + prefixPay x p l k) + (1-p i) * prefixPay x p l (k+1)

/-- A gate that uses slots only to enforce the capacity limit. -/
def scheduled (D : Law ℕ) (a : ℕ → ℝ → Coin) : Gate := ⟨D, fun b _ x ↦ a b x⟩

/-- The game with a fixed eligibility test has precisely the prefix payoff. -/
theorem play_scheduled (D : Law ℕ) (a : ℕ → ℝ → Coin) (d : Fin n → ℕ) (x : Fin n → ℝ)
    (l : List (Fin n)) (k : ℕ) (h : History n) :
    play ((scheduled D a).atLabel d) x l k h =
      prefixPay x (fun i ↦ a (d i) (x i)) l k := by
  induction l generalizing k h with
  | nil => rfl
  | cons i l ih =>
    cases k with
    | zero => rfl
    | succ k => rw [play, prefixPay, ih, ih]; rfl

/-- Counting each accepted price as one gives capped utilization, in every order. -/
theorem prefixPay_one (p : Fin n → ℝ) (l : List (Fin n)) (hl : l.Nodup) (k : ℕ) :
    prefixPay (fun _ ↦ 1) p l k = capped k l.toFinset p := by
  induction l generalizing k with
  | nil => simp [prefixPay, capped]
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hl
    cases k with
    | zero => simp [prefixPay]
    | succ k =>
      rw [prefixPay, List.toFinset_cons, capped_insert _ (by simpa),
        ih hn, ih hn, add_comm]

/-- Each price is weighted by its own eligibility and by the vacancy probability
computed from potential successes of strictly earlier rivals. -/
theorem prefixPay_eq (x p : Fin n → ℝ) (d : Fin n → ℕ) (r : Equiv.Perm (Fin n))
    (l : List (Fin n)) (hl : l.Pairwise (before d r)) (k : ℕ) :
    prefixPay x p l k =
      ∑ i ∈ l.toFinset, x i * p i * countMean (l.toFinset.erase i)
        (fun j ↦ if before d r j i then p j else 0) (vacancy k) := by
  induction l generalizing k with
  | nil => simp [prefixPay]
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hl
    have hn : a ∉ l.toFinset := fun h ↦
      before_asymm (ha a (List.mem_toFinset.mp h)) (ha a (List.mem_toFinset.mp h))
    cases k with
    | zero => simp [prefixPay, show vacancy 0 = (fun _ ↦ 0) by funext; simp [vacancy]]
    | succ k =>
      have hz (i) (hi : i ∈ l.toFinset) :
          (if before d r i a then p i else 0) = 0 :=
        ite_eq_right (before_asymm (ha i (List.mem_toFinset.mp hi)))
      rw [prefixPay, ih ht, ih ht, List.toFinset_cons, sum_insert hn, erase_insert hn,
        countMean_zero hz, mul_add, mul_comm (p a) (x a), add_assoc, mul_sum, mul_sum,
        ← sum_add_distrib]
      congr 1
      · simp [vacancy]
      refine sum_congr rfl fun i hi ↦ ?_
      have hn' : a ≠ i := by rintro rfl; contradiction
      have hv : (fun j ↦ vacancy (k+1) (j+1)) = vacancy k := by funext j; simp [vacancy]
      rw [erase_insert_of_ne hn', countMean_insert _ (fun hm ↦ hn (mem_of_mem_erase hm)),
        ite_eq_left (ha i (List.mem_toFinset.mp hi)), hv]
      ring

end KUnitProphet
