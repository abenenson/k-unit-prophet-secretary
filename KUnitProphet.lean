module

public import KUnitProphet.Model
public import KUnitProphet.Counts
public import KUnitProphet.Bounds
public import KUnitProphet.Comparison
public import KUnitProphet.Calibration
public import KUnitProphet.Dates
public import KUnitProphet.Schedule
public import KUnitProphet.Static
public import KUnitProphet.TwoSlot
public import KUnitProphet.TrimReward
public import KUnitProphet.Cases
public import KUnitProphet.GeneralResults
public import KUnitProphet.Direct.Result
public import KUnitProphet.GeneralFaithfulness
public import KUnitProphet.TwoSlotExample.Result
public import KUnitProphet.TwoSlotConstant
public import KUnitProphet.IID.Result

/-!
# The k-unit prophet secretary problem

Independent nonnegative offers in uniform random order with a capacity constraint.
The general game assumes only that the expected top-k sum is finite.

* `direct_gain_general` improves the static guarantee for every k ≥ 2.
* `two_slot_general` gives the stronger guarantee for two slots.
* `two_slot_constant_eq_general` identifies the finite and general infima.

See `two_slot_separation` for the strict comparison with identical laws.
-/
