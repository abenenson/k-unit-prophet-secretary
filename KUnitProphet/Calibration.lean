module

public import KUnitProphet.Equalization
public import KUnitProphet.Comparison
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite calibration at a certified Poisson upper point

Adding arbitrarily many zero trials preserves every count observable. Applying
equalization and the extra-trial identity to each finite padded problem removes
the one-trial loss by the Archimedean property of the reals.
-/

public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι]

/-- Padding with an arbitrary finite set of impossible trials preserves the count law. -/
theorem countMean_pad (S : Finset ι) (T : Finset ℕ) (p : ι → ℝ) (f : ℕ → ℝ) :
    countMean (S.disjSum T) (Sum.elim p (fun _ ↦ 0)) f = countMean S p f := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      have h : (∅ : Finset ι).disjSum (insert j T) =
          insert (Sum.inr j) ((∅ : Finset ι).disjSum T) := by
        ext x
        cases x <;> simp
      rw [h, countMean_insert _ (by simpa using hj)]
      rw [ih]
      simp
  | @insert i S hi ih =>
    have h : (insert i S).disjSum T = insert (Sum.inl i) (S.disjSum T) := by
      ext x
      cases x <;> simp
    rw [h, countMean_insert _ (by simpa using hi), countMean_insert _ hi, ih, ih]
    rfl

private theorem finite_bound (S : Finset ι) (p : ι → ℝ) (k : ℕ) (x : ℝ) (hk : 0 < k)
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x)
    (hc : capped k S p ≤ poissonCap k x) :
    (S.card : ℝ) * capped k S p ≤ (S.card + 1 : ℝ) * x * acceptance k S p := by
  obtain ⟨r, hr, he, ha⟩ := equalize k S p hp
  have hq (i : ι) (_ : i ∈ S) : (fun _ : ι ↦ r) i ∈ Set.Icc (0 : ℝ) 1 := hr
  have hm := mean_le_of_capped hk hq hx (he.le.trans hc)
  rw [sum_const, nsmul_eq_mul] at hm
  have hn : 0 ≤ acceptance k S (fun _ ↦ r) :=
    countMean_nn hq (fun j ↦ by exact le_min zero_le_one (by positivity))
  rw [← he]
  calc
    _ ≤ (S.card : ℝ) * ((S.card + 1 : ℝ) * r * acceptance k S (fun _ ↦ r)) :=
      mul_le_mul_of_nonneg_left (equal_bound k S hr) (by positivity)
    _ = (S.card + 1 : ℝ) * (S.card * r) * acceptance k S (fun _ ↦ r) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) ha hn (by positivity)

/-- Calibration for independent Bernoulli trials of any finite size.
If the capped mean is at most the Poisson capped mean at `x`, the raw mean is
at most `x` and the rank acceptance probability times `x` covers utilization. -/
theorem calibration (S : Finset ι) (p : ι → ℝ) (k : ℕ) (x : ℝ) (hk : 0 < k)
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x)
    (hc : capped k S p ≤ poissonCap k x) :
    (∑ i ∈ S, p i) ≤ x ∧ capped k S p ≤ x * acceptance k S p := by
  refine ⟨mean_le_of_capped hk hp hx hc, ?_⟩
  by_contra! h
  have hd := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt (x * acceptance k S p / (capped k S p - x * acceptance k S p))
  let T := S.disjSum (range n)
  let q : ι ⊕ ℕ → ℝ := Sum.elim p (fun _ ↦ 0)
  have hq (i : ι ⊕ ℕ) (hi : i ∈ T) : q i ∈ Set.Icc (0 : ℝ) 1 := by
    cases i with
    | inl j => exact hp j (inl_mem_disjSum.mp hi)
    | inr j => exact ⟨le_rfl, zero_le_one⟩
  have he : capped k T q = capped k S p := countMean_pad S _ p _
  have ha : acceptance k T q = acceptance k S p := countMean_pad S _ p _
  have hu := finite_bound T q k x hk hq hx (he.le.trans hc)
  rw [he, ha, show T.card = S.card + n by simp [T], Nat.cast_add] at hu
  linarith only [hu, (div_lt_iff₀ hd).mp hn,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) hd.le]

/-- Calibration at the static anchor of a finite family of independent trials. -/
theorem calibration_gamma (S : Finset ι) (p : ι → ℝ) (k : ℕ) (hk : 0 < k)
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) (hc : capped k S p = k * gamma k) :
    (∑ i ∈ S, p i) ≤ k ∧ gamma k ≤ acceptance k S p := by
  obtain ⟨hm, ha⟩ := calibration S p k k hk hp (by positivity)
    (hc.trans (poissonCap_self k).symm).le
  rw [hc] at ha
  exact ⟨hm, le_of_mul_le_mul_left ha (by positivity)⟩

end KUnitProphet
