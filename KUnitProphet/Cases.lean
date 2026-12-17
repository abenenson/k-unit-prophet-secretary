module

public import KUnitProphet.ShortWindow
public import KUnitProphet.TrimReward

/-!
# Reduction to the moving reserve

The moving reserve is needed only for capacities of at least 576
when the anchor cutoff exceeds or equals twice the band width.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n k : ℕ}

/-- At the large-capacity switch, choose exactly this real mass of
optional offers. A fractional guard is implemented by comparing against
the integer number of slots left. -/
def buffer (k : ℕ) := Real.sqrt k / 12

/-- Parameters remaining after the static and short-window cases. -/
structure Reserve (I : Instance n) (k : ℕ) where
  A : Anchor I k
  hk : 576 ≤ k
  P : A.Pool
  total : ∑ i, P.q i = buffer k

theorem gain_cases (I : Instance n) (k : ℕ) (hk : 2 ≤ k) :
    Achieves I k ∨ Nonempty (Reserve I k) := by
  rcases le_total n k with hn | hn
  · left
    refine ⟨static (fun _ ↦ 1), ?_⟩
    rw [static_all I hn]
    exact mul_le_of_le_one_left (prophet_nn ..) (gain_factor_le_one hk)
  obtain ⟨A⟩ := anchor_exists I (by omega : 0 < k) hn
  by_cases ht : A.Tight
  · rcases lt_or_ge k 576 with hs | hs
    · left
      rcases le_total A.t (2*A.width) with h | h
      · exact A.short_upper ht hs h
      · exact A.short_lower ht hs h
    · rcases le_total A.t (2*A.width) with h | h
      · exact .inl (A.large_upper ht hs h)
      · have hx := Anchor.large_sqrt hs
        obtain ⟨P, hm⟩ := A.pool_exists ht h (show 0 < buffer k by unfold buffer; positivity)
          (by unfold buffer; linarith)
        exact .inr ⟨A, hs, P, hm⟩
  exact .inl (A.of_loose hk ht)

/-- For independent nonnegative finite-support laws, the uniform gain
holds at every capacity from 2 through 575. -/
theorem short_gain (I : Instance n) (k : ℕ) (hk : 2 ≤ k) (hs : k < 576) :
    (gamma k + 1 / (2^52 * Real.sqrt k)) * prophet I k ≤ online I k := by
  rcases gain_cases I k hk with ha | hr
  · obtain ⟨g, h⟩ := ha
    exact h.trans (Gate.reward_le_online I k g)
  · obtain ⟨R⟩ := hr
    exact (hs.not_ge R.hk).elim

end KUnitProphet
