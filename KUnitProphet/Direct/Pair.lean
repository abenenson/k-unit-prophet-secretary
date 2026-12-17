module

public import KUnitProphet.Direct.Exchange
public import KUnitProphet.Factorial

/-!
# Two prices and one date

Force the static ticket while leaving its date random. The other tag fixes
a candidate and its date, with its relative order still uniform.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {n k : ℕ} {I : Instance n} {A : Anchor I k} (P : A.Pool) (D : Law ℕ)

/-- Probability that label l follows the filler at i in bucket b for fixed ranks. -/
def follow (b : ℕ) (r : Rank n) (i l : Fin n) :=
  D.mean fun c ↦ bit (b < c ∨ b = c ∧ r i < r l)

/-- The common tail estimate needed by the loss argument. The allowance of
one extra unit includes the forced static, whose date remains independent. -/
def Tail (B : ℕ → ℕ) (k : ℕ) (T : ℝ) : Prop :=
  ∀ {n : ℕ} (i : Fin n) (p : Fin n → ℝ), (∀ l, p l ∈ Set.Icc (0:ℝ) 1) →
    (∑ l ∈ univ.erase i, p l) ≤ (k:ℝ)+1 →
    ∀ b ∈ D.support, 0 < b →
    (uniform fun r : Rank n ↦ countMean (univ.erase i)
      (fun l ↦ follow D b r i l * p l) (fun q ↦ bit (B b < q))) ≤ T

/-- Replace only the ticket at label j, keeping its sampled date. -/
def force (j : Fin n) (u : Ticket) (w : Fin n → Trial) :=
  Function.update w j (u, (w j).2)

theorem condition_ticket (j : Fin n) (f : (Fin n → Trial) → ℝ) :
    joint (P.trials D) f =
      (P.draw j).mean (fun u ↦ joint (P.trials D) fun w ↦ f (force j u w)) := by
  let H (v : Fin n → Ticket) (d : Fin n → ℕ) := f (fun l ↦ (v l, d l))
  refine (joint_pair P.draw (fun _ ↦ D) H).symm.trans ?_
  rw [joint_condition _ j]
  refine Law.mean_congr _ fun u _ ↦ ?_
  rw [joint_pair P.draw (fun _ ↦ D) (fun v ↦ H (Function.update v j u))]
  refine joint_congr _ fun w _ ↦ congrArg f ?_
  funext l
  by_cases h : l = j <;> simp [h, force]

/-- Static probabilities after forcing the ticket at label j to be static. -/
def certain (A : Anchor I k) (j l : Fin n) := if l = j then (1:ℝ) else A.p l

theorem certain_mem (A : Anchor I k) (j l : Fin n) : certain A j l ∈ Set.Icc (0:ℝ) 1 := by
  unfold certain
  split
  · simp
  · exact A.mem l

theorem certain_sum (A : Anchor I k) (i j : Fin n) :
    (∑ l ∈ univ.erase i, certain A j l) ≤ (k:ℝ)+1 := by
  have h (l : Fin n) (_ : l ∈ univ) : certain A j l ≤ A.p l + if l = j then 1 else 0 := by
    unfold certain
    split <;> simp [(A.mem l).1]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ ↦
    (certain_mem A j l).1).trans ((sum_le_sum h).trans ?_)
  simpa [sum_add_distrib] using A.mean_le

/-- Test whether l is static and follows candidate i after forcing static label j. -/
def succeeds (j i : Fin n) (b : ℕ) (r : Rank n) (l : Fin n) (v : Trial) : Prop :=
  (l = j ∨ v.1.2 = .base) ∧ (b < v.2 ∨ b = v.2 ∧ r i < r l)

instance (j i : Fin n) (b : ℕ) (r : Rank n) (l : Fin n) :
    DecidablePred (succeeds j i b r l) := fun _ ↦ by unfold succeeds; infer_instance

theorem succeeds_mean (j i : Fin n) (b : ℕ) (r : Rank n) (l : Fin n) :
    (P.trials D l).mean (fun v ↦ bit (succeeds j i b r l v)) =
      follow D b r i l * certain A j l := by
  by_cases h : l = j
  · simp [succeeds, h, Anchor.Pool.trials, Law.mean_pair, follow, certain]
    exact Law.mean_const (P.draw j) (follow D b r i j)
  · simpa [succeeds, h, follow, certain, P.mean_base] using
      test_mean P D l .base (fun c ↦ b < c ∨ b = c ∧ r i < r l)

theorem followers_fixed {j i : Fin n} (hij : i ≠ j) {u : Ticket} (hu : u.2 = .base)
    (v : Trial) (r : Rank n) (w : Fin n → Trial) :
    let y := force j u (Function.update w i v)
    followers (dates y) (flags y) r i =
      (univ.erase i).filter (fun l ↦ succeeds j i v.2 r l (w l)) := by
  dsimp only
  ext l
  rw [followers, mem_filter, mem_filter, mem_erase, mem_bases]
  by_cases he : l = i
  · simp [he, before]
  by_cases hj : l = j
  · simp [before, succeeds, dates, flags, force, hj, hu, hij, Ne.symm hij]
  · simp [before, succeeds, dates, flags, force, hj, he, hij]

variable {B : ℕ → ℕ} {T : ℝ}

/-- One static ticket and one distinct dated candidate. Only the latter has a
fixed date. No acceptance event appears in the conditioning. -/
theorem two_tag (ht : Tail D B k T) {j i : Fin n} (hij : i ≠ j) {u : Ticket}
    (hu : u.2 = .base) (v : Trial) (hv : v ∈ (P.trials D i).support) :
    (joint (P.trials D) fun w ↦
      let y := force j u (Function.update w i v)
      exposure B (flags y) (dates y) i) ≤ bit (v.1.2 = .fill ∧ 0 < v.2) * T := by
  dsimp only [exposure]
  rw [joint_uniform]
  by_cases h : v.1.2 = .fill ∧ 0 < v.2
  · rw [bit_true h, one_mul]
    refine le_trans ?_ (ht i (certain A j) (certain_mem A j)
      (certain_sum A i j) _ (mem_product.mp hv).2 h.2)
    refine uniform_le fun r ↦ ?_
    have he := count_filter (P.trials D) (univ.erase i) (succeeds j i v.2 r)
      (fun q ↦ bit (B v.2 < q))
    simp only [succeeds_mean] at he
    rw [← he]
    refine joint_mono _ fun w _ ↦ bit_le fun hi ↦ ?_
    have hy := (mem_filter.mp hi).2
    rw [followers_fixed hij hu] at hy
    simpa [dates, force, hij] using hy
  · rw [bit_false h, zero_mul, ← uniform_const (α := Rank n) 0]
    refine uniform_le fun r ↦ ?_
    rw [← joint_const (P.trials D) 0]
    refine joint_mono _ fun w _ ↦ le_of_eq (bit_false fun hc ↦ h ?_)
    simpa [flags, dates, force, hij] using mem_candidates.mp (mem_filter.mp hc).1

theorem static_exposure (ht : Tail D B k T) (ht₀ : 0 ≤ T)
    (i j : Fin n) {u : Ticket} (hu : u.2 = .base) :
    (joint (P.trials D) fun w ↦ exposure B (flags (force j u w)) (dates (force j u w)) i)
    ≤ late D * P.q i * T := by
  by_cases e : i = j
  · subst i
    have hz (w : Fin n → Trial) (r : Rank n) :
        bit (j ∈ danger B (dates (force j u w)) (flags (force j u w)) r) = 0 := by
      apply bit_false
      intro h
      have he := (mem_candidates.mp (mem_filter.mp h).1).1
      simp [flags, force, hu] at he
    simp only [exposure, hz, uniform_const, joint_const]
    exact mul_nonneg (mul_nonneg (late_nn D) (P.mem j).1) ht₀
  rw [joint_condition _ i]
  refine (Law.mean_mono _ fun v hv ↦ two_tag P D ht e hu v hv).trans_eq ?_
  rw [Law.mean_mul_right, test_mean P D i .fill (0 < ·), P.mean_fill]
  rfl

end KUnitProphet.Direct
