module

public import KUnitProphet.TwoSlotExample.Offers
public import KUnitProphet.FiniteBridge

/-!
# One step of the two-slot Bellman recursion

`payout_mean` commutes positive scaling through each observed-price maximum.
`sum_payouts` matches the list of labels with a finite sum over the unseen set.
-/

@[expose] public noncomputable section

namespace KUnitProphet.TwoSlotExample.Layer

open Finset

/-- Equality of the two scaled real values with their integer numerators. -/
def Matches (u v : ℝ) (s : Slots) : Prop := u = s.1 ∧ v = s.2

/-- Total weight contributed by a single label. -/
def factor (p : Item) : ℕ := p.elim q (fun _ ↦ 1)

private theorem choose_cast {d : ℕ} {u v : ℝ} {s : Slots}
    (h : Matches (d * u) (d * v) s) (x : ℕ) :
    Matches (d * max ((x : ℝ) + 0) u) (d * max ((x : ℝ) + u) v) (choose d s x) := by
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  simp only [Matches, choose, Nat.cast_max, Nat.cast_add, Nat.cast_mul,
    mul_max_of_nonneg _ _ hd, add_zero, mul_add, h.1, h.2, mul_comm (d : ℝ) (x : ℝ),
    add_comm ((x : ℝ) * d), max_comm _ (s.1 : ℝ), max_comm _ (s.2 : ℝ), and_self]

/-- At each stock, integrate the better action after observing the value. The scale
contains the child mass and the total weight of the current mark. -/
theorem payout_mean (p : Item) {d : ℕ} {u v : ℝ} {s : Slots}
    (h : Matches (d * u) (d * v) s) :
    Matches (((factor p * d : ℕ) : ℝ) * (prize p).toLaw.mean (fun x ↦ max (x + 0) u))
      (((factor p * d : ℕ) : ℝ) * (prize p).toLaw.mean (fun x ↦ max (x + u) v))
      (payout p d s) := by
  cases p with
  | none =>
    exact ⟨ordinary_mean d _ (fun x ↦ (choose d s x).1) (fun x ↦ (choose_cast h x).1),
      ordinary_mean d _ (fun x ↦ (choose d s x).2) (fun x ↦ (choose_cast h x).2)⟩
  | some x =>
    rw [sure_mean, sure_mean, show factor (some x) = 1 from rfl, one_mul]
    exact choose_cast h x

/-- Add one contribution per distinct label, even when several have the same tag. -/
theorem sum_payouts {N : ℕ} (F : Fin N → Item) (l : List (Fin N)) (hl : l.Nodup)
    (u v : Fin N → ℝ) (w : Item → Slots) (hw : ∀ i ∈ l, Matches (u i) (v i) (w (F i))) :
    Matches (∑ i ∈ l.toFinset, u i) (∑ i ∈ l.toFinset, v i)
      ((l.map F).foldl (fun z p ↦ plus z (w p)) (0,0)) := by
  suffices ∀ z : Slots, Matches (z.1 + ∑ i ∈ l.toFinset, u i) (z.2 + ∑ i ∈ l.toFinset, v i)
      ((l.map F).foldl (fun t p ↦ plus t (w p)) z) by
    simpa using this (0,0)
  induction l with
  | nil => simp [Matches]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    intro z
    rw [List.map_cons, List.foldl_cons, List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp hi),
      sum_insert (mt List.mem_toFinset.mp hi)]
    have hi' := hw i List.mem_cons_self
    have ht := ih hl (fun j hj ↦ hw j (List.mem_cons_of_mem _ hj)) (plus z (w (F i)))
    simp only [Matches, hi'.1, hi'.2, ← add_assoc]
    simpa only [Matches, plus, Nat.cast_add] using ht

end KUnitProphet.TwoSlotExample.Layer
