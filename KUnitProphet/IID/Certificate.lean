module

/-!
# Two-choice coverage on a rational grid

The cutoffs are in thousandths of an expected count. Each grid unit
is one eighth of an expected count. Floor division rounds the coverage
of each inventory state down at every step.
-/

@[expose] public section

namespace KUnitProphet.IID

def rates : List (Nat × Nat) :=
  [(50,1183),(111,1360),(178,1527),(257,1828),(336,1998),(425,2164),
   (518,2506),(614,2675),(715,2837),(819,3257),(929,3427),(1041,3946),
   (1678,4145),(2330,4893),(3040,5137),(3677,5365),(4485,7647),(6138,9446)]

def point (i : Nat) := rates[min i 17]?.getD (0,0)

def duration (n : Nat) := if n = 150 then 900 else n

def select (n j : Nat) : Nat × Nat :=
  if n = 150 then point ((899-j)/50) else
  let w := 18*(2*(n-j)-1)-n
  let i := w/(2*n)
  let d := w%(2*n)
  let mix := fun x y => ((2*n-d)*x+d*y)/(2*n)
  let p := point i
  let q := point (i+1)
  (if j = 0 then 1000*n else min (1000*n) (mix p.1 q.1),
   if j ≤ 1 then 1000*n else min (1000*n) (mix p.2 q.2))

def unit := 10^12

def update (n i j : Nat) (r : Nat × Nat) : Nat × Nat :=
  let (a,b) := select n j
  let t := 1000 * duration n
  let x := unit * min a (125*i)
  let y := unit * min b (125*i)
  if n = 150 then
    let s := (t*r.1+x)/(t+a)
    (s, (t*r.2+b*s+y)/(t+b))
  else
    (((t-a)*r.1+x)/t, ((t-b)*r.2+b*r.1+y)/t)

def rows (n i : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | j+1 => update n i j (rows n i j)

def score (n i : Nat) := (rows n i (duration n)).2

/-- Comparison at a grid endpoint with the tangent at rate t/16. -/
def test (n i t : Nat) : Bool :=
  let k := n-2
  let d := 16*n
  let f := (d-t)^k
  let m := d^(k+2)
  decide (5*unit*(2*m + 2*i*n*(d+k*t)*f) ≤
    6*score n i*m + 5*unit*(2*d*d+2*k*t*d+(k+1)*k*t*t)*f)

def cells (n : Nat) : Nat → Bool
  | 0 => true
  | i+1 =>
    let t := if i = 0 then 0 else 2*i+1
    test n i t && test n (i+1) t && cells n i

def check (n : Nat) : Bool :=
  let l := min 80 (8*n)
  cells n l && decide (10*unit ≤ 6*score n l)

def batch (a : Nat) : Nat → Bool
  | 0 => true
  | b+1 => check (a+b) && batch a b

end KUnitProphet.IID
