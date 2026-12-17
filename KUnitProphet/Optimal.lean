module

public import KUnitProphet.Borel

/-!
# Optimality for general laws

The threshold rule attains the supremum over admissible policies.
At each history the Bellman integrand bounds the policy integrand,
so the latter is integrable even for unbounded offers.
-/

@[expose] public noncomputable section

namespace KUnitProphet

namespace General

open Finset MeasureTheory Filter

variable {n k : ℕ}

variable (I : Instance n k)

theorem eval_nn (π : Policy n) (m : ℕ) (S : Finset (Fin n)) (r : ℕ) (h : History n) :
    0 ≤ Bellman.eval (mean I) π m S r h := by
  induction m generalizing S r h with
  | zero => exact le_rfl
  | succ m ih =>
    cases r with
    | zero => exact le_rfl
    | succ r =>
      rw [Bellman.eval]
      refine div_nonneg (sum_nonneg fun i _ ↦ integral_nonneg_of_ae ?_) (Nat.cast_nonneg _)
      filter_upwards [I.nonneg i] with v hv
      exact Bellman.mix_nonneg _ (add_nonneg hv (ih _ _ _)) (ih _ _ _)

/-- At any history, an admissible policy is bounded by the Bellman continuation
with the same remaining labels and capacity. -/
theorem eval_le_value {π : Policy n} (hπ : Admissible π) (m : ℕ) (S : Finset (Fin n))
    (r : ℕ) (hr : r ≤ k) (h : History n) :
    Bellman.eval (mean I) π m S r h ≤ Bellman.value (mean I) m S r := by
  induction m generalizing S r h with
  | zero => exact le_rfl
  | succ m ih =>
    cases r with
    | zero => exact le_rfl
    | succ r =>
      rw [Bellman.eval, Bellman.value]
      refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
      let T := S.erase i
      let f (v : ℝ) := Bellman.mix (π h (r+1) i v)
        (v + Bellman.eval (mean I) π m T r ((i, v, true) :: h))
        (Bellman.eval (mean I) π m T (r+1) ((i, v, false) :: h))
      let g (v : ℝ) := max (v + Bellman.value (mean I) m T r)
        (Bellman.value (mean I) m T (r+1))
      have hfg : f ≤ g := fun v ↦ Bellman.mix_le _
        (add_le_add le_rfl (ih T r (Nat.le_of_succ_le hr) _)) (ih T (r+1) hr _)
      have hg : Integrable g (I.law i) := integrable_step I (by omega) i _ _
      have hf : Integrable f (I.law i) := by
        refine hg.mono' (measurable_step I hπ m T r h i).aestronglyMeasurable ?_
        filter_upwards [I.nonneg i] with v hv
        have hn : 0 ≤ f v := Bellman.mix_nonneg _
          (add_nonneg hv (eval_nn I π _ _ _ _)) (eval_nn I π _ _ _ _)
        rw [Real.norm_of_nonneg hn]
        exact hfg v
      exact integral_mono hf hg hfg

/-- Every Borel policy with full recall is bounded by the online value. -/
theorem reward_le_online {π : Policy n} (hπ : Admissible π) : reward I π ≤ online I :=
  eval_le_value I hπ n univ k le_rfl []

/-- A Borel threshold policy attains the general online value. -/
theorem optimal_reward : reward I (Bellman.optimal (mean I)) = online I :=
  Bellman.optimal_eval (mean I) n k [] (by simp [Bellman.remaining])

/-- For independent nonnegative laws with finite expected top-k sum, the Bellman
value is exactly the supremum over admissible policies in uniform random order. -/
theorem online_eq_sSup :
    online I = sSup {r | ∃ π : Policy n, Admissible π ∧ reward I π = r} := by
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, optimal_admissible I, optimal_reward I⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact reward_le_online I hπ

end General
end KUnitProphet
