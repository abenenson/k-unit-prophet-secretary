module

public import KUnitProphet.CapMix
public import KUnitProphet.Static

/-!
# An offline bound using fractional price components

Split every realized price into a floor, two bounded components and a
residual. For each bounded component, independent randomized eligibility
dominates the contribution of every fixed subset of at most k labels.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

section
variable {ι : Type} [DecidableEq ι] {S T : Finset ι} {p : ι → ℝ} {k : ℕ}

theorem countMean_filter (S : Finset ι) (P : ι → Prop) [DecidablePred P] (p : ι → ℝ)
    (f : ℕ → ℝ) :
    countMean S (fun i ↦ if P i then p i else 0) f = countMean (S.filter P) p f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    rw [countMean_insert _ hi, filter_insert, ih, ih]
    by_cases h : P i
    · rw [ite_eq_left h, ite_eq_left h, countMean_insert _ (by simp [hi])]
    · simp [h]

theorem capped_of_card (hc : S.card ≤ k) (p : ι → ℝ) : capped k S p = ∑ i ∈ S, p i := by
  rw [← countMean_id]
  refine sum_congr rfl fun T ht ↦ ?_
  simp only [min_eq_right ((card_le_card (mem_powerset.mp ht)).trans hc)]

/-- With a fixed budget of at most k names, their summed probabilities are a
lower bound for the expected number of independent successes that fit. -/
theorem sum_le_capped (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1)
    (hs : T ⊆ S) (hc : T.card ≤ k) : ∑ i ∈ T, p i ≤ capped k S p := by
  have h (i) (hi : i ∈ S) : (if i ∈ T then p i else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    split
    · exact hp _ hi
    · exact ⟨le_rfl, zero_le_one⟩
  have he := capped_mono k (p := fun i ↦ if i ∈ T then p i else 0) h hp
    (fun i hi ↦ by split <;> first | exact le_rfl | exact (hp i hi).1)
  unfold capped at he
  rw [countMean_filter, filter_mem_eq_inter, inter_eq_right.mpr hs] at he
  exact (capped_of_card hc p).symm.le.trans he

theorem capped_nn (k : ℕ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ capped k S p :=
  countMean_nn hp fun _ ↦ Nat.cast_nonneg _

end

private theorem topK_components (k : ℕ) {v d w : ℝ} (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (a c : ℝ → Coin)
    (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x) (h : ∀ x, x ≤ v + d*a x + w*c x + g x) (x : Fin n → ℝ) :
    topK k x ≤ k*v + d*capped k univ (fun i ↦ a (x i)) +
      w*capped k univ (fun i ↦ c (x i)) + ∑ i, g (x i) := by
  have hm (f : ℝ → Coin) (i) (_ : i ∈ univ) :
      (f (x i) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (f _).property
  apply sup'_le
  intro T _
  split
  next hc =>
    calc
      _ ≤ ∑ i ∈ T, (v + d*a (x i) + w*c (x i) + g (x i)) :=
        sum_le_sum fun i _ ↦ h _
      _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
          ← mul_sum, ← mul_sum]
        exact add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hv)
          (mul_le_mul_of_nonneg_left (sum_le_capped (hm a) (subset_univ T) hc) hd))
          (mul_le_mul_of_nonneg_left (sum_le_capped (hm c) (subset_univ T) hc) hw))
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ hg _)
  next =>
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) hv)
      (mul_nonneg hd (capped_nn _ (hm a)))) (mul_nonneg hw (capped_nn _ (hm c))))
      (sum_nonneg fun _ _ ↦ hg _)

/-- Two bounded price components and an arbitrary nonnegative residual. -/
theorem prophet_residual (I : Instance n) (k : ℕ) {v d w : ℝ} (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (a c : ℝ → Coin)
    (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x) (h : ∀ x, x ≤ v + d*a x + w*c x + g x) :
    prophet I k ≤ k*v + d*capped k univ (prob I a) +
      w*capped k univ (prob I c) + ∑ i, (I i).toLaw.mean g := by
  let L (i : Fin n) := (I i).toLaw
  have he (f : ℝ → Coin) :
      (joint L fun x ↦ capped k univ (fun i ↦ f (x i))) = capped k univ (prob I f) :=
    joint_count L univ (fun _ x ↦ f x) _
  refine (joint_mono L fun x _ ↦ topK_components k hv hd hw a c g hg h x).trans_eq ?_
  simp only [joint_add, joint_const, joint_sum, joint_mul, he]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ ↦ joint_coord L i g)

/-- Use two fractional price components to upper bound the actual prophet. -/
theorem prophet_components (I : Instance n) (k : ℕ) {v d w u : ℝ} (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (a c : ℝ → Coin)
    (h : ∀ x, x ≤ v + d*a x + w*c x + max (x-u) 0) :
    prophet I k ≤ k*v + d*capped k univ (prob I a) +
      w*capped k univ (prob I c) + ∑ i, premium I u i := by
  exact prophet_residual I k hv hd hw a c (fun x ↦ max (x-u) 0) (fun _ ↦ le_max_right ..) h

end KUnitProphet
