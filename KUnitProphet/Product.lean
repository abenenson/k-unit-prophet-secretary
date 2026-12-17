module

public import KUnitProphet.Orders
public import KUnitProphet.Bernoulli
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite product expectations

Expectation is linear and positive. Products of functions of distinct labels
factor even for deterministic laws and zero-mass atoms.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {α β : Type} {n : ℕ}

namespace Law

/-- Expected value under one finite law. -/
def mean (L : Law α) (f : α → ℝ) := ∑ v ∈ L.support, L.mass v * f v

variable (L : Law α) (f g : α → ℝ) (c : ℝ)

@[simp] theorem mean_const : L.mean (fun _ ↦ c) = c := by
  rw [mean, ← sum_mul, L.total, one_mul]

theorem mean_add : L.mean (fun v ↦ f v + g v) = L.mean f + L.mean g := by
  simp [mean, mul_add, sum_add_distrib]

theorem mean_sub : L.mean (fun v ↦ f v - g v) = L.mean f - L.mean g := by
  simp [mean, mul_sub, sum_sub_distrib]

theorem mean_mul : L.mean (fun v ↦ c * f v) = c * L.mean f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem mean_mul_right : L.mean (fun v ↦ f v * c) = L.mean f * c := by
  simp [mean, sum_mul, mul_assoc]

theorem mean_sum (S : Finset β) (w : β → α → ℝ) :
    L.mean (fun v ↦ ∑ i ∈ S, w i v) = ∑ i ∈ S, L.mean (w i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

variable {f g}

theorem mean_mono (h : ∀ v ∈ L.support, f v ≤ g v) : L.mean f ≤ L.mean g :=
  sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (h v hv) (L.nonneg v hv)

theorem mean_congr (h : ∀ v ∈ L.support, f v = g v) : L.mean f = L.mean g :=
  sum_congr rfl fun v hv ↦ congrArg (L.mass v * ·) (h v hv)

theorem mean_nn (h : ∀ v ∈ L.support, 0 ≤ f v) : 0 ≤ L.mean f :=
  sum_nonneg fun v hv ↦ mul_nonneg (L.nonneg v hv) (h v hv)

theorem mean_mem (h : ∀ v ∈ L.support, f v ∈ Set.Icc (0 : ℝ) 1) :
    L.mean f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨L.mean_nn fun v hv ↦ (h v hv).1,
    (L.mean_mono (g := fun _ ↦ 1) fun v hv ↦ (h v hv).2).trans_eq (L.mean_const 1)⟩

end Law

variable (L : Fin n → Law α) (f g : (Fin n → α) → ℝ) (c : ℝ)

theorem joint_add : joint L (fun x ↦ f x + g x) = joint L f + joint L g := by
  simp [joint, mul_add, sum_add_distrib]

theorem joint_sub : joint L (fun x ↦ f x - g x) = joint L f - joint L g := by
  simp [joint, mul_sub, sum_sub_distrib]

theorem joint_mul : joint L (fun x ↦ c * f x) = c * joint L f := by
  unfold joint
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem joint_mul_right : joint L (fun x ↦ f x * c) = joint L f * c := by
  simp [joint, sum_mul, mul_assoc]

theorem joint_sum (S : Finset β) (w : β → (Fin n → α) → ℝ) :
    joint L (fun x ↦ ∑ i ∈ S, w i x) = ∑ i ∈ S, joint L (w i) := by
  simp only [joint, mul_sum]
  rw [sum_comm]

theorem joint_congr {f g : (Fin n → α) → ℝ}
    (h : ∀ x, (∀ i, x i ∈ (L i).support) → f x = g x) : joint L f = joint L g :=
  sum_congr rfl fun x hx ↦ congrArg ((∏ i, (L i).mass (x i)) * ·) (h x (Fintype.mem_piFinset.mp hx))

/-- Factor a product of single-coordinate observables. -/
theorem joint_prod (w : Fin n → α → ℝ) :
    joint L (fun x ↦ ∏ i, w i (x i)) = ∏ i, (L i).mean (w i) := by
  unfold Law.mean joint
  rw [prod_univ_sum]
  simp only [prod_mul_distrib]

/-- Factorization on a subset of coordinates. -/
theorem joint_prod_on (S : Finset (Fin n)) (w : Fin n → α → ℝ) :
    joint L (fun x ↦ ∏ i ∈ S, w i (x i)) = ∏ i ∈ S, (L i).mean (w i) := by
  have he (i) : (L i).mean (fun v ↦ if i ∈ S then w i v else 1) =
      if i ∈ S then (L i).mean (w i) else 1 := by
    by_cases hi : i ∈ S <;> simp [hi]
  simpa only [he, prod_ite_mem, univ_inter] using
    joint_prod L (fun i x ↦ if i ∈ S then w i x else 1)

/-- The marginal law of each coordinate is the specified law. -/
theorem joint_coord (i : Fin n) (u : α → ℝ) :
    joint L (fun x ↦ u (x i)) = (L i).mean u := by
  simpa using joint_prod_on L {i} (fun _ ↦ u)

end KUnitProphet
