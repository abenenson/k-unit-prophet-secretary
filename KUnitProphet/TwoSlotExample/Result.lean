module

public import KUnitProphet.TwoSlotExample.Online
public import KUnitProphet.TwoSlotExample.Offline
public import KUnitProphet.Embedding
import Mathlib.Tactic.FieldSimp

/-!
# A two-slot instance with ratio below 0.831494030377093193

`two_slot_example_bound` and `two_slot_example_bound_general` give the same 402-label witness in both models.
The benchmark is strictly positive and the comparison uses exact integer arithmetic.
-/

@[expose] public noncomputable section

namespace KUnitProphet

namespace TwoSlotExample

open Layer

/-- Four hundred independent copies of the eight-point law and two sure offers.
All 402 labels participate in the uniform random arrival order. -/
def witness : Instance 402 := game n

/-- The same two-slot example as a product of atomic probability measures. -/
def exampleLaw : General.Instance 402 2 := General.embed witness 2

/-- The general online optimum equals the ungrouped permutation numerator divided by
402! times the product of the ordinary weights. -/
theorem online_exact :
    General.online exampleLaw = ((perLabel (n+2) (labels n [a,b])).2 : ℝ) /
      ((n+2).factorial * (q : ℝ)^n) := by
  rw [exampleLaw, General.online_embed]
  exact online_game n

/-- The general prophet value equals the product-weighted top-two sum divided by
the product of the ordinary weights. -/
theorem prophet_exact :
    General.prophet exampleLaw =
      (Layer.draw law n (fun ys ↦ top (a :: b :: ys)) : ℝ) / (q : ℝ)^n := by
  rw [exampleLaw, General.prophet_embed]
  exact prophet_game n

private theorem normalize {u p f c d : ℕ} {w : ℝ} (hw : 0 < w)
    (hf : 0 < f) (hd : 0 < d) (h : u * d < f * p * c) :
    0 < (p : ℝ) / w ∧ (u : ℝ) / (f * w) / (p / w) < (c : ℝ) / d := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hf' : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨div_pos hp' hw, ?_⟩
  have ht : (u : ℝ) * d < f * (p : ℝ) * c := by exact_mod_cast h
  field_simp
  exact ht

/-- Read a strict integer comparison as a bound on the actual optimal ratio. -/
theorem game_ratio (j c d : ℕ) (hd : 0 < d)
    (h : (perLabel (j+2) (labels j [a,b])).2 * d <
      fac (j+2) * Layer.draw law j (fun ys ↦ top (a :: b :: ys)) * c) :
    0 < KUnitProphet.prophet (game j) 2 ∧
    KUnitProphet.online (game j) 2 / KUnitProphet.prophet (game j) 2 < (c : ℝ) / d := by
  rw [prophet_game, online_game]
  rw [fac_eq] at h
  exact normalize (pow_pos q_pos_real j) (Nat.factorial_pos _) hd h

end TwoSlotExample

/-- With two slots, the finite-support witness has strictly positive expected top-two
sum and optimal online ratio strictly below 0.831494030377093193. -/
theorem two_slot_example_bound :
    0 < prophet TwoSlotExample.witness 2 ∧
    online TwoSlotExample.witness 2 / prophet TwoSlotExample.witness 2 < (831494030377093193 : ℝ) / 10^18 := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using!
    TwoSlotExample.game_ratio TwoSlotExample.n 831494030377093193 (10^18) (by decide +kernel)
      TwoSlotExample.Layer.labeled_strict

/-- For two slots in the general model, independent nonnegative atomic laws with
finite positive expected top-two sum have optimal ratio below 0.831494030377093193
on this explicit instance. -/
theorem two_slot_example_bound_general :
    0 < General.prophet TwoSlotExample.exampleLaw ∧
    General.online TwoSlotExample.exampleLaw / General.prophet TwoSlotExample.exampleLaw <
      (831494030377093193 : ℝ) / 10^18 := by
  rw [TwoSlotExample.exampleLaw, General.online_embed, General.prophet_embed]
  exact two_slot_example_bound

/-- The finite-support example also rules out the rounder factor 0.8315
for the two-slot online optimum. -/
theorem two_slot_example_below_8315 :
    online TwoSlotExample.witness 2 < (1663 / 2000 : ℝ) * prophet TwoSlotExample.witness 2 := by
  apply (div_lt_iff₀ two_slot_example_bound.1).mp
  simpa only [Nat.cast_ofNat] using!
    (TwoSlotExample.game_ratio TwoSlotExample.n 1663 2000 (by decide +kernel) TwoSlotExample.Layer.below_8315).2

end KUnitProphet
