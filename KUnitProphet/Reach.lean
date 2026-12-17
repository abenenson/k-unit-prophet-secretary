module

public import KUnitProphet.Mixture
public import KUnitProphet.Prefix
public import KUnitProphet.Exposure

/-!
# Exposure of a focal label with independent buckets

After averaging the other dates, a rival contributes its mass in
earlier buckets plus a fraction of its mass in the focal bucket.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Remove a distinguished coordinate, averaging the independent count parameters
conditional on its value. No division by a probability is needed. -/
theorem joint_focal {α : Type} (L : Fin n → Law α) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) (w : α → ℝ) (p : α → Fin n → α → ℝ) (f : ℕ → ℝ) :
    (joint L fun x ↦ w (x i) * countMean S (fun j ↦ p (x i) j (x j)) f) =
      (L i).mean fun a ↦ w a * countMean S (fun j ↦ (L j).mean (p a j)) f := by
  classical
  let W (a b : α) := if b = a then w a else 0
  have e (a) (ha : a ∈ (L i).support) : (L i).mean (W a) = (L i).mass a * w a := by
    simp [W, Law.mean, mul_ite, ha]
  calc
    _ = joint L (fun x ↦ ∑ a ∈ (L i).support, W a (x i) *
          countMean S (fun j ↦ p a j (x j)) f) := by
      refine joint_congr L fun x hx ↦ ?_
      simp [W, ite_mul, hx i]
    _ = _ := by
      rw [joint_sum]
      refine sum_congr rfl fun a ha ↦ ?_
      rw [joint_tag L hi (W a) (p a) f, e a ha, mul_assoc]

/-- Eligibility mass strictly before bucket b. -/
def prior (D : Law ℕ) (b : ℕ) (p : ℕ → ℝ) := D.mean fun c ↦ if c < b then p c else 0

/-- Eligibility mass in a bucket, with the convention of zero off the support. -/
def during (D : Law ℕ) (b : ℕ) (p : ℕ → ℝ) := D.mean fun c ↦ if c = b then p c else 0

/-- Probability of available capacity at a focal arrival in bucket b. -/
def reach (D : Law ℕ) (k : ℕ) (p : Fin n → ℕ → ℝ) (i : Fin n) (b : ℕ) :=
  ∫ z in (0 : ℝ)..1, countMean (univ.erase i)
    (fun j ↦ prior D b (p j) + z * during D b (p j)) (vacancy k)

private theorem prior_split (D : Law ℕ) (p : ℕ → ℝ) (b : ℕ) (i j : Fin n) (r : Rank n) :
    (D.mean fun c ↦ if c < b ∨ c = b ∧ r j < r i then p c else 0) =
    prior D b p + if r j < r i then during D b p else 0 := by
  by_cases h : r j < r i
  · rw [ite_eq_left h, prior, during, ← Law.mean_add]
    refine D.mean_congr fun c _ ↦ ?_
    rcases lt_trichotomy c b with he | rfl | he
    · simp [he, he.ne]
    · simp [h]
    · simp [he.ne', he.not_gt]
  · simp [h, prior]

/-- Exchange the uniform tie-breaking permutation, the iid buckets and the
count of rival successes to obtain the single-label exposure formula. -/
theorem focal_reach (D : Law ℕ) (k : ℕ) (p : Fin n → ℕ → ℝ) (i : Fin n) (w : ℕ → ℝ) :
    (uniform fun r : Rank n ↦ joint (fun _ ↦ D) fun d ↦ w (d i) *
      countMean (univ.erase i) (fun j ↦ if before d r j i then p j (d j) else 0) (vacancy k)) =
    D.mean fun b ↦ w b * reach D k p i b := by
  let P (r : Rank n) (b : ℕ) (j : Fin n) (c : ℕ) :=
    if c < b ∨ c = b ∧ r j < r i then p j c else 0
  have h (r : Rank n) := joint_focal (fun _ ↦ D) (notMem_erase i univ) w (P r) (vacancy k)
  change (uniform fun r : Rank n ↦ joint (fun _ ↦ D) fun d ↦ w (d i) *
    countMean (univ.erase i) (fun j ↦ P r (d i) j (d j)) (vacancy k)) = _
  simp only [h, P, prior_split]
  simp only [Law.mean, uniform_sum, uniform_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [rank_average (fun j ↦ prior D b (p j)) (fun j ↦ during D b (p j)) (notMem_erase i univ)]
  rfl

end KUnitProphet
