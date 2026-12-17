module

public import KUnitProphet.IID.Grid
public import KUnitProphet.IID.Bellman
public import KUnitProphet.IID.Layers
public import KUnitProphet.IID.Checks
import Mathlib.Tactic.Positivity

/-! # A common linear combination of grid evaluations -/

@[expose] public noncomputable section

namespace KUnitProphet.IID

open Finset

/-- Aggregate layers over one partition containing all marginal prices that
will be queried. This works for discrete laws with arbitrary real masses. -/
theorem aggregate (P : Prize) (n : ℕ) (hn : 2 ≤ n) (D : Finset ℝ) :
    ∃ L : Mixer, Monotone L ∧
      5*unit*prophet (fun _ : Fin n ↦ P) 2 ≤ 6*L (result (min n 150)) ∧
      ∀ (a : ℕ) (d : ℝ), d ∈ D → 0 ≤ d →
        L (ask a) ≤ a*d + 1000*n*excess P d := by
  let S := P.support ∪ D.filter (0 ≤ ·)
  have hs : P.support ⊆ S := subset_union_left
  obtain ⟨w,hw⟩ := partition S fun x hx ↦ by
    rcases mem_union.mp hx with h|h
    · exact P.value_nonneg _ h
    · exact (mem_filter.mp h).2
  let b := fun s ↦ capped 2 (univ : Finset (Fin n)) (fun _ ↦ probAt P s)
  have cert (s : ℝ) : Supported (min n 150) (n*probAt P s) (b s) := by
    have hc : b s = cap (n-2) (probAt P s) := two _ (by simp; omega)
    rw [hc]
    have e := all_layers checks (n-2) _ (probAt_mem P s)
    rwa [Nat.sub_add_cancel hn,
      show ((n-2:ℕ):ℝ)+2 = (n:ℝ) by exact_mod_cast Nat.sub_add_cancel hn] at e
  unfold Supported at cert
  choose f hf hc hb using cert
  let L : Mixer := ∑ s ∈ S, w s • f s
  have eq (g : ℕ → ℝ) : L g = ∑ s ∈ S, w s * f s g := by
    simp [L, LinearMap.sum_apply]
  refine ⟨L, ?_, ?_, ?_⟩
  · intro g h le
    rw [eq, eq]
    exact sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (hf s le) (hw.1 _ hs)
  · refine (mul_le_mul_of_nonneg_left (layer_bound P hs hw n)
      (by positivity : (0:ℝ) ≤ 5*unit)).trans ?_
    rw [eq, mul_sum, mul_sum]
    refine sum_le_sum fun s h ↦ ?_
    rw [mul_left_comm (5*(unit:ℝ)), mul_left_comm (6:ℝ)]
    exact mul_le_mul_of_nonneg_left (hb s) (hw.1 _ h)
  · intro a d hd hd0
    rw [eq]
    have h := layer_cost P hs hw (a:ℝ) (1000*n) d (by positivity) (by positivity)
      (mem_union_right _ (mem_filter.mpr ⟨hd,hd0⟩))
    refine le_trans (sum_le_sum fun s h' ↦ mul_le_mul_of_nonneg_left (hc s a) (hw.1 _ h')) ?_
    simpa only [mul_assoc, excess] using h

end KUnitProphet.IID
