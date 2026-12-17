module

public import KUnitProphet.TwoSlotExample.Certificate
import Mathlib.Tactic.Ring

/-!
# The two largest marks on an integer grid

The offline recursion keeps tied values at different labels. The exact
shortage at each level gives the expected top-two numerator.
-/

@[expose] public section

namespace KUnitProphet.TwoSlotExample.Layer

set_option maxHeartbeats 800000

/-- Marks paired with their integer weights. -/
abbrev Law := List (Nat × Nat)

/-- Finite integral with multiplicities, before dividing by the total mass. -/
def tally (l : Law) (f : Nat → Nat) : Nat :=
  l.foldr (fun p z ↦ p.2 * f p.1 + z) 0

theorem tally_cons (p : Nat × Nat) (l : Law) (f : Nat → Nat) :
    tally (p :: l) f = p.2 * f p.1 + tally l f := rfl

theorem tally_add (l : Law) (f g : Nat → Nat) :
    tally l (fun x ↦ f x + g x) = tally l f + tally l g := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [tally_cons, tally_cons, tally_cons, ih]; ring

theorem tally_mul (l : Law) (c : Nat) (f : Nat → Nat) :
    tally l (fun x ↦ c * f x) = c * tally l f := by
  induction l with
  | nil => exact (Nat.mul_zero c).symm
  | cons p l ih => rw [tally_cons, tally_cons, ih]; ring

theorem tally_congr (l : Law) (f g : Nat → Nat)
    (h : ∀ p ∈ l, f p.1 = g p.1) : tally l f = tally l g := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [tally_cons, tally_cons, h p (by simp), ih (fun z hz ↦ h z (by simp [hz]))]

theorem tally_carry (l : Law) (f : Nat → Nat) (u : Nat) :
    l.foldl (fun z p ↦ z + p.2 * f p.1) u = u + tally l f := by
  induction l generalizing u with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons, ih, tally_cons, Nat.add_assoc]

/-- Total weight of the atoms. -/
def total (l : Law) := tally l (fun _ ↦ 1)

theorem tally_const (l : Law) (c : Nat) : tally l (fun _ ↦ c) = c * total l := by
  simpa [total] using tally_mul l c (fun _ ↦ 1)

/-- All ordered lists of iid outcomes, with their exact product weights. -/
def draw (l : Law) : Nat → (List Nat → Nat) → Nat
  | 0, f => f []
  | j+1, f => tally l (fun x ↦ draw l j (fun xs ↦ f (x :: xs)))

theorem draw_add (l : Law) (j : Nat) (f g : List Nat → Nat) :
    draw l j (fun xs ↦ f xs + g xs) = draw l j f + draw l j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih => simp only [draw, ih, tally_add]

theorem draw_mul (l : Law) (j c : Nat) (f : List Nat → Nat) :
    draw l j (fun xs ↦ c * f xs) = c * draw l j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => simp only [draw, ih, tally_mul]

theorem draw_const (l : Law) (j c : Nat) :
    draw l j (fun _ ↦ c) = c * (total l)^j := by
  induction j with
  | zero => simp [draw]
  | succ j ih => simp only [draw, ih, tally_const, Nat.pow_succ, Nat.mul_assoc]

theorem draw_congr (l : Law) (j : Nat) (f g : List Nat → Nat)
    (h : ∀ xs, (∀ x ∈ xs, x ∈ l.map Prod.fst) → f xs = g xs) :
    draw l j f = draw l j g := by
  induction j generalizing f g with
  | zero => exact h [] (by simp)
  | succ j ih =>
    simp only [draw]
    apply tally_congr
    intro p hp
    apply ih
    intro xs hs
    apply h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact List.mem_map.mpr ⟨p,hp,rfl⟩
    · exact hs x hm

/-- Indicator that the mark reaches the threshold. -/
def ind (x y : Nat) : Nat := if x ≤ y then 1 else 0

/-- Number of marks reaching a threshold. -/
def hits (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => ind x y + hits x ys

/-- Two largest marks with multiplicity, zero-padded. -/
def pair : List Nat → Nat × Nat
  | [] => (0,0)
  | y :: ys => (max y (pair ys).1, max (min y (pair ys).1) (pair ys).2)

/-- Sum of the two largest marks with zero padding. -/
def top (xs : List Nat) := (pair xs).1 + (pair xs).2

theorem ordered (ys : List Nat) : (pair ys).2 ≤ (pair ys).1 := by
  induction ys with
  | nil => exact Nat.le_refl 0
  | cons y ys ih => simp only [pair]; omega

/-- Offline skip/take recursion for the two largest marks. -/
theorem top_cons (y : Nat) (ys : List Nat) :
    top (y :: ys) = max (top ys) (y + (pair ys).1) := by
  have := ordered ys
  simp only [top, pair]
  omega

/-- At each positive threshold the two registers contain up to two hits. -/
theorem layer (x : Nat) (hx : 0 < x) (ys : List Nat) :
    ind x (pair ys).1 + ind x (pair ys).2 = min 2 (hits x ys) := by
  induction ys with
  | nil => simp [pair, hits, ind, Nat.not_le.mpr hx]
  | cons y ys ih =>
    have := ordered ys
    simp only [pair, hits, ind] at ih ⊢
    by_cases A : x ≤ y <;> by_cases B : x ≤ (pair ys).1 <;> by_cases C : x ≤ (pair ys).2 <;>
      simp only [le_max_iff, le_min_iff, A, B, C, ite_true, ite_false, or_true, or_false,
        and_true, and_false] at ih ⊢ <;> omega

/-- Integrate a finite staircase on a positive grid. -/
def area (prev : Nat) : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => (x-prev)*f x + area x xs f

theorem area_add (p : Nat) (xs : List Nat) (f g : Nat → Nat) :
    area p xs (fun x ↦ f x + g x) = area p xs f + area p xs g := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp only [area, ih]; ring

theorem area_congr (p : Nat) (xs : List Nat) (f g : Nat → Nat)
    (h : ∀ x ∈ xs, f x = g x) : area p xs f = area p xs g := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [area]
    rw [h x (by simp), ih x (fun z hz ↦ h z (by simp [hz]))]

theorem pair_mem (S : Nat → Prop) (h0 : S 0) (ys : List Nat) (h : ∀ y ∈ ys, S y) :
    S (pair ys).1 ∧ S (pair ys).2 := by
  induction ys with
  | nil => exact ⟨h0,h0⟩
  | cons y ys ih =>
    obtain ⟨hu,hv⟩ := ih (fun z hz ↦ h z (by simp [hz]))
    have hy := h y (by simp)
    simp only [pair, max_def, min_def]
    split_ifs <;> simp_all

/-- The only grid hypothesis is the single-mark area identity. -/
theorem pathwise (grid ys : List Nat) (pos : ∀ x ∈ grid, 0 < x)
    (cover : ∀ y ∈ ys, area 0 grid (fun x ↦ ind x y) = y) :
    top ys = area 0 grid (fun x ↦ min 2 (hits x ys)) := by
  have z : area 0 grid (fun x ↦ ind x 0) = 0 := by
    have hz (p : Nat) (xs : List Nat) (hs : ∀ x ∈ xs, 0 < x) :
        area p xs (fun x ↦ ind x 0) = 0 := by
      induction xs generalizing p with
      | nil => rfl
      | cons a as ih =>
        have ha := hs a (by simp)
        rw [area, ih a (fun t ht ↦ hs t (by simp [ht]))]; simp [ind, Nat.not_le.mpr ha]
    exact hz 0 grid pos
  obtain ⟨h1,h2⟩ := pair_mem (fun y ↦ area 0 grid (fun x ↦ ind x y) = y) z ys cover
  rw [← area_congr 0 grid _ _ (fun x h ↦ layer x (pos x h) ys), area_add, h1, h2]
  rfl

/-- Weight at or above a threshold. -/
def tailWt (l : Law) (x : Nat) := tally l (ind x)

/-- Weight strictly below a threshold. -/
def lowWt (l : Law) (x : Nat) := total l - tailWt l x

theorem tally_split (l : Law) (x u v : Nat) :
    tally l (fun y ↦ if x ≤ y then u else v) =
      tailWt l x * u + lowWt l x * v := by
  let below : Nat → Nat := fun y ↦ if x ≤ y then 0 else 1
  have h : tailWt l x + tally l below = total l := by
    unfold total tailWt
    rw [← tally_add]
    apply tally_congr
    intro p _
    simp only [ind, below]
    split <;> rfl
  have e : lowWt l x = tally l below := by unfold lowWt; omega
  rw [e, Nat.mul_comm _ u, Nat.mul_comm _ v]
  unfold tailWt
  rw [← tally_mul, ← tally_mul, ← tally_add]
  apply tally_congr
  intro p _
  simp only [below, ind]
  split <;> simp

/-- Total number of missing hits across the weighted draws for a target of `r` hits. -/
def shortage (l : Law) (j x r : Nat) :=
  draw l j (fun ys ↦ r - hits x ys)

theorem shortage_step (l : Law) (j x r : Nat) :
    shortage l (j+1) x (r+1) =
      tailWt l x * shortage l j x r + lowWt l x * shortage l j x (r+1) := by
  rw [← tally_split, shortage, draw]
  apply tally_congr
  intro p _
  split <;> rename_i h <;> simp [hits, ind, h, shortage, ← Nat.sub_sub]

theorem shortage_one (l : Law) (j x : Nat) :
    shortage l j x 1 = (lowWt l x)^j := by
  induction j with
  | zero => simp [shortage, draw, hits]
  | succ j ih =>
    have hz : shortage l j x 0 = 0 := by simp [shortage, draw_const]
    rw [shortage_step, hz, ih, Nat.pow_succ]; ring

/-- Only zero or one success can leave a deficit when the target is two. -/
theorem shortage_two (l : Law) (j x : Nat) :
    shortage l j x 2 =
      2 * (lowWt l x)^j + j * tailWt l x * (lowWt l x)^(j-1) := by
  induction j with
  | zero => simp [shortage, draw, hits]
  | succ j ih =>
    rw [shortage_step, shortage_one, ih, Nat.pow_succ, Nat.add_sub_cancel]
    cases j with
    | zero => simp only [Nat.zero_sub, Nat.zero_mul, Nat.pow_zero]; ring
    | succ i =>
      rw [Nat.add_sub_cancel, Nat.pow_succ]
      ring

/-- At a fixed threshold the sure marks reduce the target to zero, one or two. -/
theorem shortage_sure (l : Law) (j x a b : Nat) (hab : a ≤ b) :
    draw l j (fun ys ↦ 2 - hits x (a :: b :: ys)) =
      if x ≤ a then 0 else if x ≤ b then (lowWt l x)^j
        else 2 * (lowWt l x)^j + j * tailWt l x * (lowWt l x)^(j-1) := by
  split
  · rename_i h
    have h' := Nat.le_trans h hab
    have e (ys : List Nat) : 2 - hits x (a :: b :: ys) = 0 := by
      simp only [hits, ind, h, h', ite_true]; omega
    simp [e, draw_const]
  · rename_i h
    split
    · rename_i h'
      rw [← shortage_one]
      unfold shortage
      apply draw_congr
      intro ys _
      simp only [hits, ind, h, h', ite_true, ite_false]; omega
    · rename_i h'
      rw [← shortage_two]
      simp [hits, ind, h, h', shortage]

theorem level_sum (l : Law) (j x a b : Nat) :
    draw l j (fun ys ↦ min 2 (hits x (a :: b :: ys))) +
      draw l j (fun ys ↦ 2 - hits x (a :: b :: ys)) = 2 * total l ^ j := by
  rw [← draw_add, ← draw_const]
  apply draw_congr
  intro ys _
  omega

theorem total_law : total law = q := by decide +kernel

theorem tail_law (x : Nat) :
    law.foldl (fun s p ↦ if p.1 ≥ x then s + p.2 else s) 0 = tailWt law x := by
  have e : (fun (s : Nat) (p : Nat × Nat) ↦ if p.1 ≥ x then s + p.2 else s) =
      (fun s p ↦ s + p.2 * ind x p.1) := by
    funext s p
    unfold ind
    split <;> simp
  rw [e, tally_carry, Nat.zero_add]
  rfl

theorem draw_deficit (x : Nat) :
    draw law n (fun ys ↦ 2 - hits x (a :: b :: ys)) = deficit x := by
  rw [shortage_sure law n x a b (by decide +kernel)]
  unfold deficit lowWt
  rw [tail_law, total_law]

theorem draw_capped_hits (x : Nat) :
    draw law n (fun ys ↦ min 2 (hits x (a :: b :: ys))) = 2*q^n - deficit x := by
  have h := level_sum law n x a b
  rw [total_law, draw_deficit] at h
  exact Nat.eq_sub_of_add_eq h

/-- The expected covered area on the given grid equals the recursive sum. -/
theorem draw_area (p : Nat) (xs : List Nat) :
    draw law n (fun ys ↦ area p xs (fun x ↦ min 2 (hits x (a :: b :: ys)))) =
      propSum p xs := by
  induction xs generalizing p with
  | nil => simp [area, propSum, draw_const]
  | cons x xs ih =>
    simp only [area, propSum, draw_add, draw_mul, ih, draw_capped_hits]

/-- Positive thresholds including both sure marks and all positive atoms. -/
def grid : List Nat := a :: b :: positive.map Prod.fst

/-- Integrating the offline optimum gives the certificate's exact numerator. -/
theorem prophet_exact : draw law n (fun ys ↦ top (a :: b :: ys)) = prophet := by
  change _ = propSum 0 grid
  rw [← draw_area]
  apply draw_congr
  intro ys h
  have pos : ∀ x ∈ grid, 0 < x := by decide +kernel
  have mass_grid : ∀ y ∈ (a :: b :: law.map Prod.fst),
      area 0 grid (fun x ↦ ind x y) = y := by decide +kernel
  apply pathwise grid _ pos
  intro y hy
  apply mass_grid
  simp only [List.mem_cons] at hy ⊢
  exact hy.imp_right (fun h' ↦ h'.imp_right (h y))

end KUnitProphet.TwoSlotExample.Layer
