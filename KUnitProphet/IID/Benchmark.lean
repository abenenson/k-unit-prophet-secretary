module

public import KUnitProphet.Bernoulli
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two-choice offline layer
At fixed mean, adding a trial to a binomial count decreases its capped
expectation. On each grid cell a single supporting line bounds it above.
-/

@[expose] public noncomputable section

namespace KUnitProphet.IID

open Finset

def cap (k : ℕ) (p : ℝ) := 2 - (2+k*p)*(1-p)^(k+1)
def slope (k : ℕ) (p : ℝ) := (1+k*p)*(1-p)^k

private theorem rise {f g : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (d : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, a ≤ x → x ≤ b → 0 ≤ g x) : f a ≤ f b := by
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x _ ↦ (d x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (d x).hasDerivWithinAt)
    (fun x hx ↦ hg x (interior_subset hx).1 (interior_subset hx).2)
    (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

private theorem dc (k : ℕ) (p : ℝ) :
    HasDerivAt (cap k) ((k+2:ℝ)*slope k p) p := by
  have h := (((hasDerivAt_id' p).const_mul (k:ℝ)).const_add 2).mul
    (((hasDerivAt_id' p).const_sub 1).pow (k+1))
  unfold cap slope
  convert h.const_sub 2 using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply, pow_succ]
  ring

private theorem ds (k : ℕ) (p : ℝ) :
    HasDerivAt (slope (k+1)) (-((k:ℝ)+1)*(k+2)*p*(1-p)^k) p := by
  have h := (((hasDerivAt_id' p).const_mul ((k+1:ℕ):ℝ)).const_add 1).mul
    (((hasDerivAt_id' p).const_sub 1).pow (k+1))
  unfold slope
  convert h using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply, pow_succ]
  ring

private theorem decreasing (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    slope k y ≤ slope k x := by
  cases k with
  | zero => simp [slope]
  | succ k =>
    apply neg_le_neg_iff.mp
    apply rise h (fun t ↦ (ds k t).neg)
    intro t ht hu
    have hp := hx.trans ht
    have hq := sub_nonneg.mpr (hu.trans hy)
    simp only [neg_mul, neg_neg]
    positivity

theorem tangent (k : ℕ) {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    cap k x ≤ cap k y + ((k:ℝ)+2)*(x-y)*slope k y := by
  let a := ((k:ℝ)+2)*slope k y
  have d (t : ℝ) := (dc k t).sub ((hasDerivAt_id' t).const_mul a)
  rcases le_total x y with h|h
  · have hl := rise h d fun t ht hu ↦ by
      rw [mul_one, sub_nonneg]
      exact mul_le_mul_of_nonneg_left (decreasing k (hx.1.trans ht) hu hy.2) (by positivity)
    dsimp [a] at hl
    linarith
  · have hl := rise h (fun t ↦ (d t).neg) fun t ht hu ↦ by
      rw [neg_nonneg, mul_one, sub_nonpos]
      exact mul_le_mul_of_nonneg_left (decreasing k hy.1 ht (hu.trans hx.2)) (by positivity)
    dsimp [a] at hl
    linarith

/-- Smooth one extra Bernoulli trial into the others at fixed total mean. -/
theorem spread (k : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : 0 ≤ q) (h : ((k:ℝ)+2)*p = (k+3)*q) :
    cap (k+1) q ≤ cap k p := by
  let z := ((k:ℝ)+2)*p
  let f := fun x ↦ cap k x + (z-((k:ℝ)+2)*x)*slope (k+1) x
  have d (x : ℝ) : HasDerivAt f
      (((k:ℝ)+2)*(k+1)*x*(1-x)^k*((k+3)*x-z)) x := by
    have e := (dc k x).add ((((hasDerivAt_id' x).const_mul ((k:ℝ)+2)).const_sub z).mul (ds k x))
    convert e using 1
    simp only [slope, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hqp : q ≤ p := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+2)
    linarith
  have hl := rise hqp d fun x hx hy ↦ by
    have h1 := hq.trans hx
    have h2 := sub_nonneg.mpr (hy.trans hp.2)
    have h3 : 0 ≤ ((k:ℝ)+3)*x-z := by
      unfold z
      rw [h]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hx (by positivity))
    positivity
  have e : cap (k+1) q = f q := by
    unfold f z
    rw [h]
    simp only [cap, slope, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  rw [e]
  exact hl.trans_eq (by simp [f,z])

private theorem one {ι : Type} [DecidableEq ι] (S : Finset ι) (p : ℝ) :
    capped 1 S (fun _ ↦ p) = 1-(1-p)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [capped]
  | @insert i S hi ih =>
    rw [capped_insert _ hi, capped_zero, ih, card_insert_of_notMem hi, pow_succ]
    ring

theorem two {ι : Type} [DecidableEq ι] {S : Finset ι} (p : ℝ) {k : ℕ}
    (h : S.card = k+2) : capped 2 S (fun _ ↦ p) = cap k p := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp at h
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    rw [capped_insert _ hi, one]
    cases k with
    | zero =>
      obtain ⟨x, hx⟩ := card_eq_one.mp (show S.card = 1 by omega)
      subst S
      rw [show ({x} : Finset ι) = insert x ∅ from rfl, capped_insert _ (notMem_empty _)]
      simp [capped, cap]
      ring
    | succ k =>
      rw [ih (k := k) (by omega), show S.card = k+2 by omega]
      simp only [cap, pow_succ, Nat.cast_add, Nat.cast_one]
      ring

end KUnitProphet.IID
