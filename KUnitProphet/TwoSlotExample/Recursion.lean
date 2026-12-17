module

public import KUnitProphet.TwoSlotExample.Levels
import Mathlib.Tactic.Ring

/-!
# Permutation recursion with integer weights

The total mass with `h` labels remaining and `j` ordinary labels is `q^j h!`.
The two numerators track stocks one and two at every state.
-/

@[expose] public section

namespace KUnitProphet.TwoSlotExample.Layer

set_option maxHeartbeats 800000

/-- Numerators for stocks one and two, respectively. -/
abbrev Slots := Nat × Nat

/-- Rescale both numerators. -/
def scale (c : Nat) (s : Slots) : Slots := (c*s.1,c*s.2)

/-- Add the contributions of two branches. -/
def plus (s t : Slots) : Slots := (s.1+t.1,s.2+t.2)

/-- Choose the better action after seeing a mark. -/
def choose (d : Nat) (s : Slots) (x : Nat) : Slots :=
  (max s.1 (x*d), max s.2 (s.1 + x*d))

/-- Weight the optimal action by the ordinary mark distribution. -/
def gamble (d : Nat) (s : Slots) : Slots :=
  (tally law (fun x ↦ (choose d s x).1), tally law (fun x ↦ (choose d s x).2))

/-- Number of permutations of the remaining labels. -/
def fac : Nat → Nat
  | 0 => 1
  | i+1 => (i+1)*fac i

theorem fac_pos (i : Nat) : 0 < fac i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => exact Nat.mul_pos (Nat.succ_pos i) ih

/-- The full permutation Bellman recursion. Use h = j + s.length.
Ordinary labels have independent draws from law, s lists the sure marks.
After seeing the next label and mark, choose the better of taking and skipping.
Child mass = (h-1)! times q for each ordinary draw still unrevealed. -/
def bell : Nat → Nat → List Nat → Slots
  | 0, _, _ => (0,0)
  | h+1, j, s =>
    s.foldl (fun z x ↦ plus z (choose (q^j*fac h) (bell h j (s.erase x)) x))
      (scale j (gamble (q^(j-1)*fac h) (bell h (j-1) s)))

theorem plus_scale (c : Nat) (s t : Slots) :
    plus (scale c s) (scale c t) = scale c (plus s t) := by
  simp [plus, scale, Nat.mul_add]

theorem choose_scale (c d : Nat) (s : Slots) (x : Nat) :
    choose (c*d) (scale c s) x = scale c (choose d s x) := by
  have e : x*(c*d) = c*(x*d) := by ring
  simp only [choose, scale, e, ← Nat.mul_add, Nat.mul_max_mul_left]

theorem gamble_scale (c d : Nat) (s : Slots) :
    gamble (c*d) (scale c s) = scale c (gamble d s) := by
  simp only [gamble, choose_scale]
  simp only [scale, tally_mul]

theorem atom_max (u v d : Nat) :
    atom u v d = tally law (fun x ↦ max u (v+x*d)) := by
  unfold atom
  rw [tally_carry law (fun x ↦ u+(v+x*d-u)) 0, Nat.zero_add]
  apply tally_congr
  intro p _
  omega

/-- The two weighted choices in the row representation. -/
def atoms (d : Nat) (s : Slots) : Slots := (atom s.1 0 d, atom s.2 s.1 d)

theorem gamble_atoms (d : Nat) (s : Slots) : gamble d s = atoms d s := by
  simp only [gamble, choose, atoms, atom_max, Nat.zero_add]

theorem step_core (j d : Nat) (s : Slots) :
    scale (j+1) (gamble (fac j*d) (scale (fac j) s)) =
      scale (fac (j+1)) (atoms d s) := by
  rw [gamble_scale, gamble_atoms, fac]
  simp [scale, Nat.mul_assoc]

/-- All eight entries of a row agree with the Bellman recursion after rescaling. -/
def Good (j : Nat) (r : Row) : Prop :=
  bell j j [] = scale (fac j) (r.aa,r.ab) ∧
  bell (j+1) j [a] = scale (fac j) (r.ba,r.bb) ∧
  bell (j+1) j [b] = scale (fac j) (r.ca,r.cb) ∧
  bell (j+2) j [a,b] = scale (fac j) (r.da,r.db)

theorem step_exact (j : Nat) (r : Row) (hr : Good j r) :
    Good (j+1) (nextRow (j+1) r) := by
  obtain ⟨h0,ha,hb,hab⟩ := hr
  let z := nextRow (j+1) r
  have d0 : q^j*fac j = fac j*q^j := Nat.mul_comm _ _
  have d1 : q^j*fac (j+1) = fac j*(q^j*(j+1)) := by rw [fac]; ring
  have d2 : q^j*fac (j+2) = fac j*(q^j*(j+1)*(j+2)) := by rw [fac, fac]; ring
  have e1 : q^(j+1)*fac (j+1) = fac (j+1)*(q^j*q) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have e2 : q^(j+1)*fac (j+2) = fac (j+1)*(q^j*q*(j+1+1)) := by
    rw [Nat.pow_succ, fac]; ring
  have z0 : bell (j+1) (j+1) [] = scale (fac (j+1)) (z.aa,z.ab) := by
    rw [bell]
    simp only [List.foldl_nil, Nat.add_sub_cancel, h0, d0, step_core]
    rfl
  have za : bell (j+1+1) (j+1) [a] = scale (fac (j+1)) (z.ba,z.bb) := by
    rw [bell]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel,
      List.erase_cons_head, ha, z0, d1, e1, step_core, choose_scale, plus_scale]
    rfl
  have zb : bell (j+1+1) (j+1) [b] = scale (fac (j+1)) (z.ca,z.cb) := by
    rw [bell]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel,
      List.erase_cons_head, hb, z0, d1, e1, step_core, choose_scale, plus_scale]
    rfl
  have za' : [a,b].erase b = [a] := by decide +kernel
  refine ⟨z0,za,zb,?_⟩
  rw [bell]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel, List.erase_cons_head,
    za', za, zb, hab, e2, d2, step_core, choose_scale, plus_scale]
  rfl

/-- The grouped recursion and the eight-state table agree at every row. -/
theorem all_rows (j : Nat) : Good j (rows j) := by
  induction j with
  | zero =>
    have null (s : Slots) : scale 0 s = (0,0) := by simp [scale]
    simp only [Good, bell, null, List.foldl_nil, List.foldl_cons]
    decide +kernel
  | succ j ih => exact step_exact j _ ih

/-- The remaining factor for the two-slot entry counts orders of ordinary labels. -/
theorem online_rows (j : Nat) : (bell (j+2) j [a,b]).2 = fac j * (rows j).db :=
  congrArg Prod.snd (all_rows j).2.2.2

/-- For any j, the permutation mass and the compressed row differ by exactly j!. -/
theorem ratio_bridge (j v u U V : Nat) (h : v = u)
    (hh : (rows j).db * U < u * (j+1) * (j+2) * V) :
    (bell (j+2) j [a,b]).2 * U < fac (j+2) * v * V := by
  have e : fac (j+2) * v = fac j * (u * (j+1) * (j+2)) := by rw [h, fac, fac]; ring
  rw [online_rows, e, Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hh (fac_pos j)

/-- Strict comparison with the target ratio in grouped form. -/
def strict (j : Nat) :=
  (bell (j+2) j [a,b]).2 * 10^18 <
    fac (j+2) * draw law j (fun ys ↦ top (a :: b :: ys)) * 831494030377093193

set_option exponentiation.threshold 512 in
set_option maxRecDepth 100000 in
theorem stochastic_strict : strict n :=
  ratio_bridge n (draw law n (fun ys ↦ top (a :: b :: ys))) prophet (10^18)
    831494030377093193 prophet_exact exact_ratio

/-! The per-label interface. A none is one ordinary arrival, a some x is a sure
arrival. Repetitions are separate labels. No grouping or sorting assumption. -/

/-- An ordinary label or a label with a sure mark. -/
abbrev Item := Option Nat

/-- Sure marks in the remaining list. -/
def marks (l : List Item) : List Nat := l.filterMap id

theorem erase_core (l : List Item) :
    (l.erase none).count none = l.count none - 1 ∧ marks (l.erase none) = marks l := by
  induction l with
  | nil => decide +kernel
  | cons p l ih =>
    cases p <;> simp_all [marks]

theorem erase_sure (l : List Item) (x : Nat) :
    (l.erase (some x)).count none = l.count none ∧
      marks (l.erase (some x)) = (marks l).erase x := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons p l ih =>
    cases p with
    | none => simp_all [marks]
    | some y =>
      by_cases h : y = x <;> simp_all [marks]

theorem group_sum (l : List Item) (u z : Slots) (v : Nat → Slots) :
    l.foldl (fun t p ↦ plus t (p.elim u v)) z =
      (marks l).foldl (fun t x ↦ plus t (v x)) (plus z (scale (l.count none) u)) := by
  induction l generalizing z with
  | nil => simp [marks, scale, plus]
  | cons p l ih =>
    rw [List.foldl_cons, ih]
    cases p <;> simp only [marks, List.filterMap_cons, id_eq, List.foldl_cons,
      List.count_cons, Option.elim, beq_iff_eq, reduceCtorEq, ite_true, ite_false]
    all_goals congr 1; simp only [plus, scale]; congr 1 <;> ring

/-- Optimal contribution for a revealed label, before sampling its mark. -/
def payout (p : Item) (d : Nat) (s : Slots) :=
  p.elim (gamble d s) (choose d s)

/-- Uncompressed permutation recursion summed over all next label positions.
Each term uses the actual erased list and its own child denominator. -/
def perLabel : Nat → List Item → Slots
  | 0, _ => (0,0)
  | h+1, l =>
    l.foldl (fun z p ↦
      let l' := l.erase p
      plus z (payout p (q^(l'.count none)*fac h) (perLabel h l'))) (0,0)

/-- Group the ordinary labels without changing the sum over next arrivals. -/
theorem order_exact (h : Nat) (l : List Item) :
    perLabel h l = bell h (l.count none) (marks l) := by
  induction h generalizing l with
  | zero => rfl
  | succ h ih =>
    let j := l.count none
    let s := marks l
    let u := gamble (q^(j-1)*fac h) (bell h (j-1) s)
    let v := fun x ↦ choose (q^j*fac h) (bell h j (s.erase x)) x
    have he (p : Item) :
        payout p (q^((l.erase p).count none)*fac h) (perLabel h (l.erase p)) =
        p.elim u v := by
      rw [ih]
      cases p with
      | none => rw [(erase_core l).1, (erase_core l).2]; rfl
      | some x => rw [(erase_sure l x).1, (erase_sure l x).2]; rfl
    have ez (w : Slots) : plus (0,0) w = w := by simp [plus]
    rw [perLabel, bell]
    simp only [he, group_sum, ez]
    rfl

/-- Canonical list with the ordinary labels first. -/
def labels (j : Nat) (s : List Nat) : List Item :=
  List.replicate j none ++ s.map some

/-- Specialize the grouping identity to a list with all ordinary tags first. -/
theorem labels_exact (j : Nat) (s : List Nat) :
    perLabel (j+s.length) (labels j s) = bell (j+s.length) j s := by
  have hs : (labels j s).count none = j ∧ marks (labels j s) = s := by
    simp [labels, marks, List.count_eq_zero]
  rw [order_exact, hs.1, hs.2]

/-- Split off zero from the eight-atom law. The positive weights total 174.
A zero still counts as an arrival. -/
theorem mark_mixture (f : Nat → Nat) :
    total positive = 174 ∧
    tally law f = (q - 174) * f 0 + tally positive f := by
  exact ⟨by decide +kernel, rfl⟩

/-- Deleting any occurrence of an ordinary tag gives the
same child mass and both continuation values even in a mixed list. -/
theorem ordinary_position (h : Nat) (front back : List Item) :
    ((front ++ none :: back).erase none).count none = (front ++ back).count none ∧
    perLabel h ((front ++ none :: back).erase none) = perLabel h (front ++ back) := by
  have hc : ((front ++ none :: back).erase none).count none =
      (front ++ back).count none := by
    rw [(erase_core _).1]
    simp
  refine ⟨hc, ?_⟩
  rw [order_exact, order_exact, hc, (erase_core _).2]
  simp [marks]

/-- Erasing a sure tag removes this occurrence when it is the first. -/
theorem sure_position (x : Nat) (front back : List Item) (hu : some x ∉ front) :
    (front ++ some x :: back).erase (some x) = front ++ back := by
  induction front with
  | nil => simp
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hu
    have hy := Ne.symm hu.1
    simp [hy, ih hu.2]

/-- Strict comparison in the full recursion over labeled arrivals. -/
def labeledStrict (j : Nat) :=
  (perLabel (j+2) (labels j [a,b])).2 * 10^18 <
    fac (j+2) * draw law j (fun ys ↦ top (a :: b :: ys)) * 831494030377093193

theorem labeled_bridge (j : Nat) (h : strict j) : labeledStrict j := by
  have e : perLabel (j+2) (labels j [a,b]) = bell (j+2) j [a,b] :=
    labels_exact j [a,b]
  unfold labeledStrict
  rw [e]
  exact h

/-- Exact ratio bound for the ungrouped recursion with 400 ordinary labels. -/
theorem labeled_strict : labeledStrict n := labeled_bridge n stochastic_strict

/-- Comparison at the coarser threshold 0.8315. -/
def cutoff (j : Nat) :=
  (perLabel (j+2) (labels j [a,b])).2 * 2000 <
    fac (j+2) * draw law j (fun ys ↦ top (a :: b :: ys)) * 1663

private theorem loosen (x y : Nat) (h : x * 10^18 < y * 831494030377093193) :
    x * 2000 < y * 1663 := by
  have t : x * 2000 * 500000000000000 < y * 1663 * 500000000000000 := by
    rw [Nat.mul_assoc, Nat.mul_assoc y]
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left y (by decide +kernel))
  exact Nat.lt_of_mul_lt_mul_right t

theorem below_cutoff (j : Nat) (h : labeledStrict j) : cutoff j :=
  loosen (perLabel (j+2) (labels j [a,b])).2
    (fac (j+2) * draw law j (fun ys ↦ top (a :: b :: ys))) h

/-- Weaker integer comparison with 1663/2000. -/
theorem below_8315 : cutoff n := below_cutoff n labeled_strict

end KUnitProphet.TwoSlotExample.Layer
