module

public import KUnitProphet.Transfer
public import KUnitProphet.TwoSlot
public import KUnitProphet.Direct.Result

/-!
# Guarantees for independent nonnegative laws with finite expected top-k sum

The uniform bound `direct_gain_general` in `KUnitProphet.Direct.Result`
implies strict improvement here. The static and two-slot bounds also
allow unbounded offers and arbitrary atoms.
-/

@[expose] public noncomputable section

namespace KUnitProphet

variable {n k : ℕ}

/-- For independent nonnegative laws with finite expected top-k sum, the online
optimum attains at least the static factor at every positive capacity. -/
theorem static_bound_general (I : General.Instance n k) (hk : 0 < k) :
    gamma k * General.prophet I ≤ General.online I :=
  transfer (fun J ↦ static_bound J k hk) I

/-- The improvement is strict for independent nonnegative laws with positive,
finite expected top-k sum and capacity at least two. -/
theorem strict_gain_general (I : General.Instance n k) (hk : 2 ≤ k)
    (hp : 0 < General.prophet I) : gamma k * General.prophet I < General.online I := by
  have hk' : 0 < k := by omega
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by positivity)) hp)
    (direct_gain_general I hk)

/-- For independent nonnegative laws with finite expected top-two sum, the
optimal online reward with two slots is at least 0.73206 times that expectation. -/
theorem two_slot_general (I : General.Instance n 2) :
    (73206 / 100000 : ℝ) * General.prophet I ≤ General.online I :=
  transfer two_slot I

end KUnitProphet
