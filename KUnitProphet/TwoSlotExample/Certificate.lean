module

/-!
# A two-slot integer certificate

Each row stores eight exact values. The kernel evaluates the recurrence
and the layer sum directly to check the strict ratio.
-/

@[expose] public section

namespace KUnitProphet.TwoSlotExample

/-- Number of independent ordinary offers. -/
def n := 400

/-- Total integer weight of an ordinary offer. -/
def q := 100*n

/-- First guaranteed offer. -/
def a := 42

/-- Second guaranteed offer. -/
def b := 59

/-- Positive prices paired with their integer weights. -/
def positive : List (Nat × Nat) :=
  [(74,37),(77,36),(91,23),(104,23),(119,24),(136,30),(10000,1)]

/-- The eight outcomes of one ordinary arrival, including zero. -/
def law : List (Nat × Nat) := (0,q-174) :: positive

/-- The eight integer atom weights sum to the denominator. -/
theorem mass : law.foldl (fun t p ↦ t+p.2) 0 = q := by decide +kernel

/-- One and two slots for each remaining sure set, in order ∅, {a}, {b}, {a,b}.
With j ordinary and m sure labels, the scale is q^j (j+m)! / j!. -/
structure Row where
  aa : Nat
  ab : Nat
  ba : Nat
  bb : Nat
  ca : Nat
  cb : Nat
  da : Nat
  db : Nat

/-- No ordinary labels remain. Both sure labels together have two possible orders. -/
def seed : Row := ⟨0,0,a,a,b,b,2*b,2*(a+b)⟩

/-- Weighted maximum of skipping and accepting. Natural subtraction clips at zero. -/
def atom (no yes w : Nat) : Nat :=
  law.foldl (fun acc (x,p) ↦ acc+p*(no+(yes+x*w-no))) 0

/-- One step of the scaled Bellman recursion for j positive. -/
def nextRow (j : Nat) (r : Row) : Row :=
  let t := q^(j-1)
  let u := t*j
  let v := u*(j+1)
  let x := t*q
  let y := x*(j+1)
  let aa := atom r.aa 0 t
  let ab := atom r.ab r.aa t
  let ba := atom r.ba 0 u + max aa (a*x)
  let bb := atom r.bb r.ba u + max ab (aa+a*x)
  let ca := atom r.ca 0 u + max aa (b*x)
  let cb := atom r.cb r.ca u + max ab (aa+b*x)
  let da := atom r.da 0 v + max ca (a*y) + max ba (b*y)
  let db := atom r.db r.da v + max cb (ca+a*y) + max bb (ba+b*y)
  ⟨aa,ab,ba,bb,ca,cb,da,db⟩

/-- Scaled Bellman values by number of remaining ordinary labels. -/
def rows : Nat → Row
  | 0 => seed
  | j+1 => nextRow (j+1) (rows j)

/-- Expected number of empty slots at threshold x, scaled by q^n. -/
def deficit (x : Nat) : Nat :=
  let r := law.foldl (fun s p ↦ if p.1 ≥ x then s + p.2 else s) 0
  let p0 := (q-r)^n
  let p1 := n*r*(q-r)^(n-1)
  if x ≤ a then 0 else if x ≤ b then p0 else 2*p0+p1

/-- Accumulate the weighted area above the preceding price. -/
def propSum (last : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x-last)*(2*(q^n)-deficit x)+propSum x xs

/-- Offline numerator with scale q^n. -/
def prophet : Nat := propSum 0 (a :: b :: positive.map Prod.fst)

/-- Offline numerator at the same scale as the full online entry. -/
def benchmark := prophet*(n+1)*(n+2)

/-- Online numerator at the two-sure, two-slot entry. -/
def online := (rows n).db

/-- The scaled expected top-two payoff is strictly positive. -/
theorem benchmark_pos : 0 < benchmark := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Strict comparison of the two numerators at their common scale. -/
theorem exact_ratio : online * 10^18 < benchmark * 831494030377093193 := by decide +kernel

end KUnitProphet.TwoSlotExample
