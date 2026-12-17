module

public import KUnitProphet.IID.Grid
import Mathlib.Tactic.Positivity

/-! # The rounded grid values are subsolutions of the Bellman inequalities. -/

@[expose] public noncomputable section

namespace KUnitProphet.IID

def leftRow (m j i : ℕ) := (rows m i j).1
def rightRow (m j i : ℕ) := (rows m i j).2
def emptyRow (_ _ : ℕ) := 0
def stage (m j : ℕ) := if m = 150 then j+1 else j
def size (m : ℕ) := 1000 * duration m

/-- The marginal price in the step comes from the left endpoint for
an explicit step, and the right endpoint for an implicit step. -/
def advances (m j a : ℕ) (R H : ℕ → ℕ → ℕ) : Prop :=
  ∀ i, size m * R (j+1) i + a * R (stage m j) i ≤
    size m * R j i + a * H (stage m j) i + unit * min a (125*i)

private theorem explicit (t a u v c : ℕ) (ha : a ≤ t) :
    t * (((t-a)*u + a*v + c)/t) + a*u ≤ t*u + a*v + c := by
  have h := Nat.mul_div_le ((t-a)*u+a*v+c) t
  have he : (t-a)*u+a*u = t*u := by rw [← Nat.add_mul, Nat.sub_add_cancel ha]
  omega

private theorem implicit (t a u v c : ℕ) :
    t * ((t*u + a*v + c)/(t+a)) + a*((t*u + a*v + c)/(t+a)) ≤ t*u + a*v + c := by
  rw [← Nat.add_mul]
  exact Nat.mul_div_le _ _

theorem clipped (m j : ℕ) (hm : m ≠ 150) :
    (select m j).1 ≤ size m ∧ (select m j).2 ≤ size m := by
  simp only [size, duration, select, ite_eq_right hm]
  constructor <;> split <;> first | exact le_rfl | exact min_le_left _ _

theorem first_row (m j : ℕ) : advances m j (select m j).1 (leftRow m) emptyRow := by
  intro i
  by_cases hm : m = 150
  · have h := implicit (size m) (select m j).1 (leftRow m j i) 0
      (unit * min (select m j).1 (125*i))
    simp only [stage, ite_eq_left hm, leftRow, emptyRow, rows, update,
      Nat.mul_zero, Nat.add_zero, size] at h ⊢
    exact h
  · have h := explicit (size m) (select m j).1 (leftRow m j i) 0
      (unit * min (select m j).1 (125*i)) (clipped m j hm).1
    simp only [stage, ite_eq_right hm, leftRow, emptyRow, rows, update,
      Nat.mul_zero, Nat.add_zero, size] at h ⊢
    exact h

theorem second_row (m j : ℕ) : advances m j (select m j).2 (rightRow m) (leftRow m) := by
  intro i
  by_cases hm : m = 150
  · have h := implicit (size m) (select m j).2 (rightRow m j i) (leftRow m (j+1) i)
      (unit * min (select m j).2 (125*i))
    simp only [stage, ite_eq_left hm, rightRow, leftRow, rows, update, size] at h ⊢
    exact h
  · have h := explicit (size m) (select m j).2 (rightRow m j i) (leftRow m j i)
      (unit * min (select m j).2 (125*i)) (clipped m j hm).2
    simp only [stage, ite_eq_right hm, rightRow, leftRow, rows, update, size] at h ⊢
    exact h

def price (L : Mixer) (R : ℕ → ℕ → ℕ) (j : ℕ) := L fun i ↦ (R j i : ℝ)

theorem weighted {m j a : ℕ} {R H : ℕ → ℕ → ℕ} (h : advances m j a R H)
    {L : Mixer} (hl : Monotone L) :
    (size m:ℝ)*price L R (j+1) + a*price L R (stage m j) ≤
    (size m:ℝ)*price L R j + a*price L H (stage m j) + unit*L (ask a) := by
  let f := fun (U : ℕ → ℕ → ℕ) l i ↦ (U l i:ℝ)
  have he : (size m:ℝ) • f R (j+1) + (a:ℝ) • f R (stage m j) ≤
      (size m:ℝ) • f R j + (a:ℝ) • f H (stage m j) + (unit:ℝ) • ask a := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ask, f]
    exact_mod_cast h i
  simpa only [map_add, map_smul, smul_eq_mul, f, price] using hl he

end KUnitProphet.IID
