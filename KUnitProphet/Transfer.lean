module

public import KUnitProphet.Dyadic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Transfer between finite and general laws

Any finite-support lower guarantee passes to independent general laws.
Convergence of the Bellman values also carries over the offline upper
bound and equality when capacity covers the whole instance.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset MeasureTheory Filter

open scoped Topology

variable {n k : ℕ}

/-- Transfer any uniform lower factor at fixed n and k from finite supports
to independent nonnegative laws with finite expected top-k sum. No positivity
of the benchmark and no bounds on the individual offers are required. -/
theorem transfer {c : ℝ} (h : ∀ J : Instance n, c * prophet J k ≤ online J k)
    (I : General.Instance n k) : c * General.prophet I ≤ General.online I := by
  refine le_of_tendsto ((General.limit_prophet I).const_mul c)
    (Eventually.of_forall fun j ↦ ?_)
  obtain ⟨J, hJ⟩ := General.rounded_finite I j
  rw [← General.rounded_prophet I j hJ]
  exact (h J).trans (General.rounded_online I j hJ)

namespace General

variable (I : Instance n k)

private theorem bellman_nn (J : KUnitProphet.Instance n) (m : ℕ) (S : Finset (Fin n))
    (r : ℕ) : 0 ≤ bellman J m S r := by
  unfold bellman
  induction m generalizing S r with
  | zero => exact le_rfl
  | succ m ih =>
    cases r with
    | zero => exact le_rfl
    | succ r =>
      rw [Bellman.value]
      refine div_nonneg (sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg _)
      exact Law.mean_nn _ fun _ _ ↦ (ih _ _).trans (le_max_right _ _)

variable {J : ℕ → KUnitProphet.Instance n}
  (hJ : ∀ j i, Represents (rounded I j i) (J j i))

include hJ in
/-- The two rounded continuation values converge jointly at every unseen set.
At each step the unrounded maximum is an integrable dominating function. -/
theorem limit_bellman (m : ℕ) (S : Finset (Fin n)) (r : ℕ) (hr : r ≤ k) :
    Tendsto (fun j ↦ bellman (J j) m S r) atTop (𝓝 (Bellman.value (mean I) m S r)) := by
  induction m generalizing S r with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    cases r with
    | zero => exact tendsto_const_nhds
    | succ r =>
      simp only [bellman, Bellman.value]
      refine Tendsto.div_const (tendsto_finsetSum S fun i _ ↦ ?_) _
      let T := S.erase i
      let g (v : ℝ) := max (v + Bellman.value (mean I) m T r)
        (Bellman.value (mean I) m T (r+1))
      let f (j : ℕ) (v : ℝ) := max (v + bellman (J j) m T r) (bellman (J j) m T (r+1))
      have hf (j : ℕ) : Measurable (f j) :=
        (measurable_id.add measurable_const).max measurable_const
      have he (j : ℕ) : means (J j) i (f j) = ∫ v, f j (roundDown j v) ∂I.law i := by
        rw [means, ← (hJ j i).integral, rounded, integral_map
          (roundDown_measurable j).aemeasurable (hf j).aestronglyMeasurable]
      change Tendsto (fun j ↦ means (J j) i (f j)) atTop (𝓝 (mean I i g))
      simp_rw [he]
      refine tendsto_integral_of_dominated_convergence g
        (fun j ↦ ((hf j).comp (roundDown_measurable j)).aestronglyMeasurable)
        (integrable_step I (by omega) i _ _) ?_ ?_
      · intro j
        filter_upwards [I.nonneg i] with v hv
        have hn : 0 ≤ f j (roundDown j v) := (bellman_nn _ _ _ _).trans (le_max_right _ _)
        rw [Real.norm_of_nonneg hn]
        exact max_le_max (add_le_add (roundDown_le j hv)
          (rounded_bellman I j (hJ j) m T r (Nat.le_of_succ_le hr)))
          (rounded_bellman I j (hJ j) m T _ hr)
      · filter_upwards [I.nonneg i] with v hv
        exact ((roundDown_tendsto hv).add (ih T r (Nat.le_of_succ_le hr))).max (ih T (r+1) hr)

include hJ in
/-- The finite policy suprema converge to the optimum over Borel policies. -/
theorem limit_online :
    Tendsto (fun j ↦ KUnitProphet.online (J j) k) atTop (𝓝 (online I)) := by
  simp_rw [online_eq_bellman]
  exact limit_bellman I hJ n univ k le_rfl

/-- For independent nonnegative laws with finite expected top-k sum, the
optimal online value is bounded by the prophet. -/
theorem online_le_prophet : online I ≤ prophet I := by
  choose J hJ using rounded_finite I
  refine le_of_tendsto_of_tendsto (limit_online I hJ) (limit_prophet I)
    (Eventually.of_forall fun j ↦ ?_)
  exact (KUnitProphet.online_le_prophet (J j) k).trans_eq (rounded_prophet I j (hJ j))

/-- If all labels fit, the optimal online value equals the expected top-k sum
for arbitrary independent nonnegative laws with finite benchmark. -/
theorem online_of_capacity (hn : n ≤ k) : online I = prophet I := by
  refine le_antisymm (online_le_prophet I) ?_
  simpa only [one_mul] using transfer (c := 1)
    (fun J ↦ by rw [one_mul, KUnitProphet.online_of_capacity J k hn]) I

end General
end KUnitProphet
