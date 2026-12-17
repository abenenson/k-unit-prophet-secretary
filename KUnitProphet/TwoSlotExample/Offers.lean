module

public import KUnitProphet.TwoSlotExample.Recursion
public import KUnitProphet.Product
import Mathlib.Tactic.Ring

/-!
# Finite laws realizing the integer lottery

`ordinary_mean` converts each weighted sum into a real expectation.
Separate indices for repeated tags ensure that the offers are independent.
-/

@[expose] public noncomputable section

namespace KUnitProphet.TwoSlotExample.Layer

open Finset

theorem q_pos : 0 < q := by decide +kernel

theorem q_pos_real : (0 : ℝ) < q := Nat.cast_pos.mpr q_pos

private theorem cast_tally (l : Law) (hl : l.Nodup) (g : ℕ → ℕ) :
    (tally l g : ℝ) = ∑ p ∈ l.toFinset, (p.2 : ℝ) * (g p.1 : ℝ) := by
  induction l with
  | nil => simp [tally]
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
    rw [tally_cons, Nat.cast_add, Nat.cast_mul, ih hl, List.toFinset_cons,
      sum_insert (mt List.mem_toFinset.mp hp)]

/-- Support of the ordinary prize law, in real units. -/
def prices := law.toFinset.image fun p ↦ (p.1 : ℝ)

/-- Probability assigned to one price, summing the weights of all atoms there. -/
def weight (v : ℝ) : ℝ :=
  (∑ p ∈ law.toFinset, if (p.1 : ℝ) = v then (p.2 : ℝ) else 0) / q

private theorem sum_weight (f : ℝ → ℝ) :
    (q : ℝ) * ∑ v ∈ prices, weight v * f v =
      ∑ p ∈ law.toFinset, (p.2 : ℝ) * f p.1 := by
  simp only [mul_sum, weight, ← mul_assoc, mul_div_cancel₀ _ q_pos_real.ne', sum_mul, ite_mul,
    zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [sum_ite_eq, ite_eq_left (show (p.1 : ℝ) ∈ prices from mem_image_of_mem _ hp)]

/-- The ordinary eight-point prize law. All weights are normalized by 40000. -/
def ordinary : Prize where
  support := prices
  mass := weight
  nonneg v _ := div_nonneg (sum_nonneg fun p _ ↦
    by split <;> first | exact Nat.cast_nonneg _ | exact le_rfl) q_pos_real.le
  total := by
    have h := sum_weight (fun _ ↦ 1)
    have ht := cast_tally law (by decide +kernel) (fun _ ↦ 1)
    rw [show tally law (fun _ ↦ 1) = q from total_law] at ht
    simp only [Nat.cast_one, mul_one] at ht h
    apply mul_left_cancel₀ q_pos_real.ne'
    rw [mul_one, h, ← ht]
  value_nonneg v hv := by
    obtain ⟨p, _, rfl⟩ := mem_image.mp hv
    exact Nat.cast_nonneg _

/-- Convert a scaled expectation under the ordinary prize law to its integer tally. -/
theorem ordinary_mean (d : ℕ) (f : ℝ → ℝ) (g : ℕ → ℕ) (h : ∀ x : ℕ, d * f x = (g x : ℝ)) :
    ((q * d : ℕ) : ℝ) * ordinary.toLaw.mean f = (tally law g : ℝ) := by
  rw [Nat.cast_mul, mul_comm (q : ℝ), mul_assoc, cast_tally law (by decide +kernel)]
  change (d : ℝ) * ((q : ℝ) * ∑ v ∈ prices, weight v * f v) = _
  rw [sum_weight, mul_sum]
  exact sum_congr rfl fun p _ ↦ by rw [mul_left_comm, h]

/-- A sure mark gives a point mass. Ordinary labels all carry the same lottery. -/
def prize : Item → Prize
  | none => ordinary
  | some x => {
    support := {(x : ℝ)}
    mass := fun _ ↦ 1
    total := by simp
    nonneg := fun _ _ ↦ zero_le_one
    value_nonneg := fun v hv ↦ (mem_singleton.mp hv).symm ▸ Nat.cast_nonneg x
  }

theorem sure_mean (x : ℕ) (f : ℝ → ℝ) : (prize (some x)).toLaw.mean f = f x := by
  simp [prize, KUnitProphet.Law.mean]

/-- Assign the tags of a list in order to distinct labels. -/
def tags (j : ℕ) (i : Fin (j+2)) : Item :=
  (labels j [a,b])[i.val]'(by simp [labels])

/-- The family has two sure labels, 42 and 59, after the `j` ordinary labels in index order.
Arrival order is uniform over all labels. -/
def game (j : ℕ) : Instance (j+2) := fun i ↦ prize (tags j i)

theorem list_tags (j : ℕ) : (List.ofFn id).map (tags j) = labels j [a,b] := by
  apply List.ext_getElem
  · simp [labels]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_ofFn, id_eq, tags]

theorem all_labels (N : ℕ) : (List.ofFn (id : Fin N → Fin N)).toFinset = univ := by
  ext i
  simp [List.mem_ofFn]

end KUnitProphet.TwoSlotExample.Layer
