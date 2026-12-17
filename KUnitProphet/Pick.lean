module

public import KUnitProphet.Marks

/-!
# Selections on a fixed tape of marks

Once prices, marks and dates are fixed, the reserve policy selects a
set of labels. The remaining number of slots determines each guard test.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Static labels pass unconditionally when there is a slot. Optional ones
also require the guard to open at the arrival bucket. -/
def pick (G : Guard) (d : Fin n → ℕ) (m : Fin n → Mark) :
    List (Fin n) → ℕ → Finset (Fin n)
  | [], _ => ∅
  | _ :: _, 0 => ∅
  | i :: l, k+1 =>
    if passes G (d i) (k+1) (m i) then insert i (pick G d m l k)
    else pick G d m l (k+1)

variable {G : Guard} {d : Fin n → ℕ} {m : Fin n → Mark}
  {l : List (Fin n)} {k : ℕ} {i : Fin n}

@[simp] theorem pick_zero (G : Guard) (d : Fin n → ℕ) (m : Fin n → Mark) (l : List (Fin n)) :
    pick G d m l 0 = ∅ := by cases l <;> rfl

theorem pick_mem (hi : i ∈ pick G d m l k) : i ∈ l := by
  induction l generalizing k with
  | nil => simp [pick] at hi
  | cons a l ih =>
    cases k with
    | zero => simp at hi
    | succ k =>
      rw [pick] at hi
      rw [List.mem_cons]
      split at hi
      · exact (mem_insert.mp hi).imp_right ih
      · exact .inr (ih hi)

theorem pick_card (G : Guard) (d : Fin n → ℕ) (m : Fin n → Mark) (l : List (Fin n)) (k : ℕ) :
    (pick G d m l k).card ≤ k := by
  induction l generalizing k with
  | nil => simp [pick]
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pick]
      split
      · exact (card_insert_le ..).trans (Nat.succ_le_succ (ih k))
      · exact ih _

theorem pick_congr {m' : Fin n → Mark} (h : ∀ i ∈ l, m i = m' i) :
    pick G d m l k = pick G d m' l k := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hl := fun j hj ↦ h j (List.mem_cons_of_mem a hj)
      rw [pick, pick, h a List.mem_cons_self, ih hl, ih hl]

/-- Sum of the selected prices on a tape of price-mark pairs. -/
def pickedPay (G : Guard) (d : Fin n → ℕ) (w : Fin n → Ticket) (l : List (Fin n)) (k : ℕ) :=
  ∑ i ∈ pick G d (fun j ↦ (w j).2) l k, (w i).1

theorem pickedPay_congr {w w' : Fin n → Ticket} (h : ∀ i ∈ l, w i = w' i) :
    pickedPay G d w l k = pickedPay G d w' l k := by
  have he := pick_congr (G := G) (d := d) (k := k)
    (m := fun j ↦ (w j).2) (m' := fun j ↦ (w' j).2) (fun i hi ↦ congrArg Prod.snd (h i hi))
  exact sum_congr he fun i hi ↦ congrArg Prod.fst (h i (pick_mem hi))

theorem pickedPay_update (G : Guard) (d : Fin n → ℕ) (w : Fin n → Ticket)
    (hi : i ∉ l) (k : ℕ) (v : Ticket) :
    pickedPay G d (Function.update w i v) (i :: l) (k+1) =
    if passes G (d i) (k+1) v.2 then v.1 + pickedPay G d w l k
    else pickedPay G d w l (k+1) := by
  let w' := Function.update w i v
  have he (j) (hj : j ∈ l) : w j = w' j :=
    (Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) ..).symm
  rw [pickedPay_congr (G := G) (d := d) (k := k) he,
    pickedPay_congr (G := G) (d := d) (k := k+1) he]
  unfold pickedPay w'
  rw [pick, Function.update_self]
  split
  · rw [sum_insert (fun h ↦ hi (pick_mem h)), Function.update_self]
  · rfl

end KUnitProphet
