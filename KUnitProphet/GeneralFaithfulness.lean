module

public import KUnitProphet.GeneralPlay
public import KUnitProphet.Resample

/-!
# Uniform-order faithfulness for Borel policies

The sequential reward agrees with actual play on an independent product
draw in uniform order. A single policy is fixed before the permutation
is sampled. The online optimum uses the same information.
-/

@[expose] public noncomputable section

namespace KUnitProphet.General

open Finset MeasureTheory

variable {n k : ℕ} {π : Policy n}

variable (I : Instance n k)

private theorem integrate_coin (p : Coin) (v : ℝ) {f g : (Fin n → ℝ) → ℝ}
    (hf : Integrable f (Measure.pi I.law)) (hg : Integrable g (Measure.pi I.law)) :
    (∫ x, Bellman.mix p (v + f x) (g x) ∂Measure.pi I.law) =
      Bellman.mix p (v + ∫ x, f x ∂Measure.pi I.law) (∫ x, g x ∂Measure.pi I.law) := by
  unfold Bellman.mix
  have hv : Integrable (fun x ↦ v + f x) (Measure.pi I.law) := (integrable_const v).add hf
  rw [integral_add (hv.const_mul p.val) (hg.const_mul (1-p.val)),
    integral_const_mul, integral_const_mul, integral_add (integrable_const _) hf]
  simp

/-- On any remaining label set, draw an independent vector of offers and a
uniform order without replacement. Its expected payoff agrees with the
fresh-draw recursion for any fixed past history and feasible remaining stock. -/
theorem draw_eval_pi (hπ : Admissible π) (m : ℕ) (S : Finset (Fin n)) (hs : S.card = m)
    (r : ℕ) (hr : r ≤ k) (h : History n) :
    (∫ x, draw m S (fun l ↦ play π x l r h) ∂Measure.pi I.law) =
      Bellman.eval (mean I) π m S r h := by
  induction m generalizing S r h with
  | zero => simp [draw, play, Bellman.eval]
  | succ m ih =>
    cases r with
    | zero =>
      have hz (x : Fin n → ℝ) (l : List (Fin n)) : play π x l 0 h = 0 := by cases l <;> rfl
      simp only [hz, draw_const hs, integral_zero, Bellman.eval]
    | succ r =>
      have hf (i) : Integrable (fun x ↦ draw m (S.erase i)
          (fun l ↦ play π x (i :: l) (r+1) h)) (Measure.pi I.law) :=
        integrable_draw I _ _ (fun l x ↦ play π x (i :: l) (r+1) h)
          (fun l ↦ integrable_play I hπ _ hr h)
      simp only [draw, Bellman.eval, mean]
      rw [integral_div, integral_finsetSum _ (fun i _ ↦ hf i)]
      congr 1
      refine sum_congr rfl fun i hi ↦ ?_
      have he : (S.erase i).card = m := by rw [card_erase_of_mem hi, hs]; rfl
      rw [integral_resample I.law i (hf i)]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      simp only [first_draw π m _ he i (notMem_erase i S)]
      have ht (t) (ht : t ≤ k) (b : Bool) :=
        integrable_draw I m (S.erase i) (fun l x ↦ play π x l t ((i,v,b) :: h))
          (fun l ↦ integrable_play I hπ l ht _)
      rw [integrate_coin I _ v (ht r (Nat.le_of_succ_le hr) true) (ht (r+1) hr false),
        ih _ he _ (Nat.le_of_succ_le hr), ih _ he _ hr]

/-- For every Borel policy with full recall, the sequential reward is the
integral of the private-coin payoff averaged over a uniform independent
arrival permutation. No unrevealed label or price is passed to the policy. -/
theorem reward_eq_pi (hπ : Admissible π) :
    reward I π = ∫ x, uniform (fun σ : Rank n ↦ play π x (List.ofFn σ) k [])
      ∂Measure.pi I.law := by
  rw [reward, ← draw_eval_pi I hπ n univ (by simp) k le_rfl]
  simp only [draw_univ]

/-- Equivalent order of averaging. The same fixed policy is run on
every permutation in this average of product integrals. -/
theorem reward_eq_uniform_integral (hπ : Admissible π) :
    reward I π = uniform (fun σ : Rank n ↦
      ∫ x, play π x (List.ofFn σ) k [] ∂Measure.pi I.law) := by
  rw [reward_eq_pi I hπ, uniform]
  simp only [uniform]
  rw [integral_div, integral_finsetSum (univ : Finset (Rank n))
    (fun σ _ ↦ integrable_play I hπ (List.ofFn σ) le_rfl [])]

/-- The online value is the payoff of one threshold policy under the
product law and an independent uniform permutation. -/
theorem online_eq_optimal_pi :
    online I = ∫ x, uniform (fun σ : Rank n ↦
      play (Bellman.optimal (mean I)) x (List.ofFn σ) k []) ∂Measure.pi I.law :=
  (optimal_reward I).symm.trans (reward_eq_pi I (optimal_admissible I))

/-- For independent nonnegative laws with finite expected top-k sum,
the online value is the supremum over Borel policies of their average
payoff. Each policy is fixed before the order and the offers are drawn. -/
theorem online_eq_pi :
    online I = sSup {y | ∃ π : Policy n, Admissible π ∧
      (∫ x, uniform (fun σ : Rank n ↦ play π x (List.ofFn σ) k []) ∂Measure.pi I.law) = y} := by
  rw [online_eq_sSup]
  congr 1
  ext y
  constructor
  · rintro ⟨π,hπ,rfl⟩
    exact ⟨π,hπ,(reward_eq_pi I hπ).symm⟩
  · rintro ⟨π,hπ,rfl⟩
    exact ⟨π,hπ,reward_eq_pi I hπ⟩

end KUnitProphet.General
