module

public import KUnitProphet.Exchange
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid

/-!
# Equal probabilities at fixed utilization

Minimize the acceptance observable on a compact fiber, then minimize the
secondary potential on the set of minimizers. This is the finite equalization
step of the Bernoulli calibration argument of N. Arnosti and W. Ma,
*Tight Guarantees for Static Threshold Policies in the Prophet Secretary Problem*,
[Operations Research 71 (2023)](https://doi.org/10.1287/opre.2022.2419),
[Appendix B.2](https://arxiv.org/pdf/2108.12893#page=34).
-/

public noncomputable section

namespace KUnitProphet

open Finset

variable {ι : Type} [DecidableEq ι]

/-- Every finite count observable is continuous in the probability vector. -/
theorem continuous_countMean (S : Finset ι) (f : ℕ → ℝ) :
    Continuous (fun p ↦ countMean S p f) := by
  unfold countMean
  fun_prop

/-- At any feasible utilization, equal probabilities minimize the acceptance
observable. The statement includes the empty family and the endpoints. -/
theorem equalize (k : ℕ) (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, capped k S (fun _ ↦ r) = capped k S p ∧
      acceptance k S (fun _ ↦ r) ≤ acceptance k S p := by
  let C := capped k S
  let A := acceptance k S
  let T := Set.Icc (0 : ι → ℝ) 1 ∩ {q | C q = C p}
  have hc : Continuous C := continuous_countMean _ _
  have ha : Continuous A := continuous_countMean _ _
  have ht : IsCompact T := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  let p' (i : ι) := if i ∈ S then p i else 0
  have he (f : ℕ → ℝ) : countMean S p' f = countMean S p f :=
    countMean_congr (fun i hi ↦ by simp [p', hi]) f
  have hu (i : ι) : p' i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold p'
    split
    · exact hp i ‹_›
    · exact ⟨le_rfl, zero_le_one⟩
  have hp' : p' ∈ T := ⟨⟨fun i ↦ (hu i).1, fun i ↦ (hu i).2⟩, he _⟩
  obtain ⟨u, hut, hu⟩ := ht.exists_isMinOn ⟨p', hp'⟩ ha.continuousOn
  have ho : Continuous (Exchange.potential S) := by
    unfold Exchange.potential
    fun_prop
  obtain ⟨v, ⟨hvt, hv⟩, hvmin⟩ := (ht.inter_right (isClosed_eq ha
    (continuous_const (y := A u)))).exists_isMinOn ⟨u, hut, rfl⟩ ho.continuousOn
  change A v = A u at hv
  have hall (i) (hi : i ∈ S) (j) (hj : j ∈ S) : v i = v j := by
    by_contra hne
    obtain ⟨w, hw, hC, hA, hP⟩ := Exchange.pair k hvt.1 hi hj hne
    have hwt : w ∈ T := ⟨hw, hC.trans hvt.2⟩
    have hwe : A w = A u := le_antisymm (hA.trans_eq hv) (hu hwt)
    exact hP.not_ge (hvmin ⟨hwt, hwe⟩)
  obtain hS | ⟨i, hi⟩ := S.eq_empty_or_nonempty
  · subst S
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [capped], by simp [acceptance]⟩
  have hv' (f : ℕ → ℝ) : countMean S (fun _ ↦ v i) f = countMean S v f :=
    countMean_congr (hall i hi) f
  exact ⟨v i, ⟨hvt.1.1 i, hvt.1.2 i⟩, (hv' _).trans hvt.2,
    (hv' _).le.trans (hv.le.trans ((hu hp').trans_eq (he _)))⟩

end KUnitProphet
