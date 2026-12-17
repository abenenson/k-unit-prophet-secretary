module

public import KUnitProphet.Direct.RankTail

/-!
# The six integer certificates

Two subtractions are guarded before natural-number reduction. Each row
uses one lower square-root bound and the largest mean on the interval.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {k : ℕ}

/-- Closed capacity interval, integer guard and lower bound in hundredths. -/
structure Row where
  lo : ℕ
  hi : ℕ
  gate : ℕ
  root100 : ℕ

/-- A row certifies a gain exceeding target millionths. With m = root100,
m/100 bounds the square root from below throughout the row. The two pass
arguments have denominator D and guarded numerators p and q. The smaller
price-weighted gain is P/Q and the suffix bound is r/s. -/
def passes (b : Row) (target : ℕ) : Bool :=
  let m := b.root100
  let L := b.gate
  let D := 100000*m*m
  let B := 37778*m*m
  let u := 10000000*(L-1)*m
  let v := 10000*(L-1)*(621*m+100000)
  let p := B-u
  let q := B-v
  let P := min (176*p*(2*D-p)) (71*q*(2*D-q))
  let Q := 400*D*D
  let r := (3*(b.hi+1))^L
  let s := 500^L * (L+1).factorial
  let M := 1000*m
  decide (2 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ 255 ∧
    0 < m ∧ m*m ≤ 10000*b.lo ∧ 1 ≤ L ∧ L ≤ b.lo ∧
    u ≤ B ∧ v ≤ B ∧
    Q*(2220*(r*M+222*s)+target*s*M) < 2220*P*s*M)

/-- Intervals with their guard thresholds and lower square-root bounds. -/
def rows : List Row :=
  [⟨2,19,1,141⟩, ⟨20,47,2,447⟩, ⟨48,80,3,692⟩,
   ⟨81,133,3,900⟩, ⟨134,195,4,1157⟩, ⟨196,255,5,1400⟩]

/-- Check contiguous coverage from lo through 255 and every row margin. -/
def cover (lo : ℕ) : List Row → Bool
  | [] => decide (lo = 256)
  | b :: bs => (decide (b.lo = lo) && passes b 102) && cover (b.hi+1) bs

theorem replay : cover 2 rows = true := by decide +kernel

/-- Reduce the small-capacity theorem to one implication per certified interval. -/
theorem dispatch (P : ℕ → Prop)
    (one : ∀ b : Row, passes b 102 = true → ∀ k, b.lo ≤ k → k ≤ b.hi → P k)
    (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 255) : P k := by
  suffices ∀ (rs : List Row) (lo : ℕ), cover lo rs = true → lo ≤ k → P k from
    this rows 2 replay hk
  intro rs
  induction rs with
  | nil =>
    intro lo h hlow
    have he : lo = 256 := by simpa [cover] using h
    omega
  | cons b bs ih =>
    intro lo h hlow
    have hh : (b.lo = lo ∧ passes b 102 = true) ∧ cover (b.hi + 1) bs = true := by
      simpa only [cover, Bool.and_eq_true, decide_eq_true_eq] using h
    by_cases hhi : k ≤ b.hi
    · exact one b hh.1.2 k (by rw [hh.1.1]; exact hlow) hhi
    · exact ih _ hh.2 (by omega)

example : passes ⟨196,255,5,1401⟩ 102 = false := by decide +kernel
example : passes ⟨196,255,5,1400⟩ 120 = false := by decide +kernel

theorem cross_margin {P Q r s M : ℕ} (hq : 0 < Q) (hs : 0 < s) (hm : 0 < M)
    (h : Q*(2220*(r*M+222*s)+102*s*M) < 2220*P*s*M) :
    0.000102 < intensity * ((P:ℝ)/Q - r/s - 222/M) := by
  have he : (Q:ℝ)*(2220*(r*M+222*s)+102*s*M) < 2220*P*s*M := by exact_mod_cast h
  norm_num [intensity]
  field_simp
  linarith only [he]

theorem ratio_phi {D p c : ℕ} (hd : 0 < D) (hp : p ≤ D) :
    ((↑(c*p*(2*D-p)):ℝ) / ↑(400*D*D)) = c/200 * phi ((p:ℝ)/D) := by
  rw [Nat.cast_mul, Nat.cast_sub (show p ≤ 2*D by omega)]
  push_cast
  unfold phi
  field_simp
  ring

theorem ratio_tail (u L : ℕ) :
    (↑((3*(u+1))^L):ℝ) / ↑(500^L * (L+1).factorial) = smallTail u L := by
  push_cast
  rw [smallTail, ← div_div, ← div_pow]
  congr 2
  norm_num [duration]
  ring

theorem ratio_root (m : ℕ) :
    (222:ℝ)/↑(1000*m) = intensity / (m/100) := by
  push_cast
  norm_num [intensity, div_eq_mul_inv, mul_inv]
  ring

/-- Positive cross multiplication, valid for either of the two columns.
The guarded subtraction and the bound on the numerator also justify the
subtraction inside the quadratic. -/
theorem column {m u L d c P : ℕ} (hm : 0 < m) (hd : d ≤ 37778*m*m)
    (hp : P ≤ c*(37778*m*m-d)*(2*(100000*m*m)-(37778*m*m-d)))
    (ht : let Q := 400*(100000*m*m)*(100000*m*m)
          let r := (3*(u+1))^L
          let s := 500^L * (L+1).factorial
          let M := 1000*m
          Q*(2220*(r*M+222*s)+102*s*M) < 2220*P*s*M) :
    let a := 0.38 - intensity - (d:ℝ)/(100000*m*m)
    0 ≤ a ∧ a ≤ 1 ∧ 0.000102 < intensity *
      (c/200 * phi a - smallTail u L - intensity/(m/100)) := by
  let D := 100000*m*m
  let p := 37778*m*m-d
  have hD : 0 < D := by unfold D; positivity
  have hP : p ≤ D := (Nat.sub_le ..).trans
    (Nat.mul_le_mul_right m (Nat.mul_le_mul_right m (by decide : 37778 ≤ 100000)))
  have he : (p:ℝ)/D = 0.38 - intensity - (d:ℝ)/(100000*m*m) := by
    unfold p D
    rw [Nat.cast_sub hd]
    push_cast
    norm_num [intensity]
    field_simp
    ring
  dsimp only
  rw [← he]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hP), ?_⟩
  have h := cross_margin (P := c*p*(2*D-p)) (Q := 400*D*D) (r := (3*(u+1))^L)
    (s := 500^L * (L+1).factorial) (M := 1000*m) (by positivity) (by positivity)
    (by positivity) (lt_of_lt_of_le ht (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2220 hp))))
  rwa [ratio_phi hD hP, ratio_tail, ratio_root] at h

end KUnitProphet.Direct
