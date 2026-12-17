module

public import KUnitProphet.Position
public import KUnitProphet.Equalization
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Polynomial moments of a uniform rank

A scalar integral evaluates a polynomial. Equality with the finite order
average follows from the chance that a specified set precedes the tag.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- The contribution of a new Bernoulli is the probability times a forward difference. -/
theorem countMean_step {ι : Type} [DecidableEq ι] {S : Finset ι} {j : ι} (p : ι → ℝ)
    (hj : j ∉ S) (f : ℕ → ℝ) :
    countMean (insert j S) p f = countMean S p f +
      p j * countMean S p (fun m ↦ f (m+1) - f m) := by
  rw [countMean_insert _ hj, countMean_sub]
  ring

variable {i : Fin n} {T S : Finset (Fin n)}

private theorem ahead_insert (j : Fin n) (T : Finset (Fin n)) (r : Rank n) :
    ahead (insert j T) i r = ahead T i r * if r j < r i then 1 else 0 := by
  by_cases h : r j < r i <;> simp [ahead, h]

/-- A probability vector affine in a common parameter gives a continuous observable. -/
theorem continuous_affine {ι : Type} [DecidableEq ι] (U : Finset ι)
    (p q : ι → ℝ) (f : ℕ → ℝ) :
    Continuous (fun z : ℝ ↦ countMean U (fun j ↦ p j + z * q j) f) :=
  (continuous_countMean U f).comp (show Continuous (fun z : ℝ ↦ fun j ↦ p j + z * q j)
    by fun_prop)

private theorem rank_moment (p q : Fin n → ℝ) (hi : i ∉ T) (hd : Disjoint S T)
    (hs : i ∉ S) (f : ℕ → ℝ) :
    (uniform fun r : Rank n ↦ ahead T i r *
      countMean S (fun j ↦ p j + if r j < r i then q j else 0) f) =
    ∫ z in (0 : ℝ)..1, z ^ T.card * countMean S (fun j ↦ p j + z * q j) f := by
  induction S using Finset.induction_on generalizing T f with
  | empty =>
    simp only [countMean_empty, mul_comm _ (f 0), uniform_mul, uniform_ahead hi,
      intervalIntegral.integral_const_mul, integral_pow]
    simp
  | @insert j S hj ih =>
    obtain ⟨hjt, hd'⟩ := disjoint_insert_left.mp hd
    have hij : i ≠ j := fun e ↦ hs (mem_insert.mpr (.inl e))
    have his : i ∉ S := fun h ↦ hs (mem_insert_of_mem h)
    let g (m : ℕ) := f (m+1) - f m
    let P (r : Rank n) (a : Fin n) := p a + if r a < r i then q a else 0
    let Q (z : ℝ) (a : Fin n) := p a + z * q a
    have hl (r : Rank n) :
        ahead T i r * countMean (insert j S) (P r) f =
        ahead T i r * countMean S (P r) f + p j * (ahead T i r * countMean S (P r) g) +
        q j * (ahead (insert j T) i r * countMean S (P r) g) := by
      rw [countMean_step _ hj, ahead_insert]
      change _ * (_ + (p j + if r j < r i then q j else 0) * countMean S (P r) g) = _
      split <;> ring
    have hr (z : ℝ) :
        z ^ T.card * countMean (insert j S) (Q z) f =
        z ^ T.card * countMean S (Q z) f + p j * (z ^ T.card * countMean S (Q z) g) +
        q j * (z ^ (insert j T).card * countMean S (Q z) g) := by
      rw [countMean_step _ hj, card_insert_of_notMem hjt, pow_succ]
      change _ * (_ + (p j + z * q j) * countMean S (Q z) g) = _
      ring
    have hc (u : ℕ) (w : ℕ → ℝ) :
        Continuous (fun z : ℝ ↦ z ^ u * countMean S (Q z) w) :=
      (continuous_id.pow u).mul (continuous_affine S p q w)
    have hf := hc T.card f
    have hg := continuous_const.mul (hc T.card g) (f := fun _ ↦ p j)
    have hm := continuous_const.mul (hc (insert j T).card g) (f := fun _ ↦ q j)
    have hdi : Disjoint S (insert j T) := disjoint_insert_right.mpr ⟨hj, hd'⟩
    change (uniform fun r ↦ ahead T i r * countMean (insert j S) (P r) f) =
      ∫ z in (0 : ℝ)..1, z ^ T.card * countMean (insert j S) (Q z) f
    simp only [hl, hr, uniform_add, uniform_mul]
    erw [intervalIntegral.integral_add ((hf.add hg).intervalIntegrable ..)
      (hm.intervalIntegrable ..), intervalIntegral.integral_add (hf.intervalIntegrable ..)
      (hg.intervalIntegrable ..), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih hi hd' his f, ih hi hd' his g,
      ih (by simp [hij, hi]) hdi his g]

/-- Average vacancy over the finite random rank of a tagged label. Rivals
contribute p from earlier buckets and q if they precede it in this bucket. -/
theorem rank_average (p q : Fin n → ℝ) (hs : i ∉ S) (f : ℕ → ℝ) :
    (uniform fun r : Rank n ↦
      countMean S (fun j ↦ p j + if r j < r i then q j else 0) f) =
    ∫ z in (0 : ℝ)..1, countMean S (fun j ↦ p j + z * q j) f := by
  simpa [ahead] using rank_moment p q (T := ∅) (by simp) (by simp) hs f

end KUnitProphet
