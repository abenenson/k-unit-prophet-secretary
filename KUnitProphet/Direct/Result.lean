module

public import KUnitProphet.Direct.Veto
public import KUnitProphet.Transfer

/-!
# The improved uniform guarantee

A calibrated static rule, a veto or a guarded late reserve suffices.
The general guarantee follows by finite approximation.
-/

@[expose] public noncomputable section

namespace KUnitProphet

variable {n k : ℕ}

theorem Direct.factor_le_one (hk : 2 ≤ k) :
    gamma k + 1/(10000*Real.sqrt k) ≤ 1 := by
  have hk' : 0 < k := by omega
  have he := Direct.eta_bound hk
  unfold Direct.eta at he
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  linarith only [he]

/-- For independent nonnegative finite-support laws and any capacity k ≥ 2,
a label-blind gate with a finite date distribution earns at least
γₖ + 10⁻⁴ / √k times the expected sum of the top k offers. -/
theorem direct_gate (I : Instance n) (k : ℕ) (hk : 2 ≤ k) : ∃ g : Gate,
    (gamma k + 1 / (10000 * Real.sqrt k)) * prophet I k ≤ g.reward I k := by
  rcases le_total n k with hn | hn
  · refine ⟨static (fun _ ↦ 1), ?_⟩
    rw [static_all I hn]
    exact mul_le_of_le_one_left (prophet_nn ..) (Direct.factor_le_one hk)
  obtain ⟨A⟩ := anchor_exists I (by omega : 0 < k) hn
  rcases le_or_gt ((gamma k + 1 / (10000 * Real.sqrt k)) * prophet I k)
      (A.gate.reward I k) with h | h
  · exact ⟨A.gate,h⟩
  have ht := Direct.narrow_of_short hk h
  rcases le_total (k*A.t) (0.375*A.L) with hc | hc
  · exact Direct.veto_case ht hc
  · exact Direct.reserve_case ht hc

/-- For independent nonnegative finite-support laws arriving in uniform order
and k ≥ 2 slots, the online optimum attains at least γₖ + 10⁻⁴ / √k times
the expected top-k sum. -/
theorem direct_gain (I : Instance n) (k : ℕ) (hk : 2 ≤ k) :
    (gamma k + 1 / (10000 * Real.sqrt k)) * prophet I k ≤ online I k := by
  obtain ⟨g,h⟩ := direct_gate I k hk
  exact h.trans (Gate.reward_le_online I k g)

/-- For independent nonnegative laws with finite expected top-k sum, in
uniform order and with k ≥ 2 slots, the online optimum attains at least
γₖ + 10⁻⁴ / √k times that sum in expectation. Atoms and unbounded support
are allowed. -/
theorem direct_gain_general (I : General.Instance n k) (hk : 2 ≤ k) :
    (gamma k + 1 / (10000 * Real.sqrt k)) * General.prophet I ≤ General.online I :=
  transfer (fun J ↦ direct_gain J k hk) I

end KUnitProphet
