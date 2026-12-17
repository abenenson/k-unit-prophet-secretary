module

public import KUnitProphet.IID.Bellman
public import KUnitProphet.IID.Rows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From a one-step coverage inequality to the true online value

When the original and test grids coincide, use the actual Bellman update.
Otherwise use the smaller right-end marginal gain on each test interval.
-/

@[expose] public noncomputable section

namespace KUnitProphet.IID

variable {P : Prize} {n m : ℕ}

def plot (n m : ℕ) (F : ℕ → ℝ) (j : ℕ) :=
  interp F (j*n/(duration m:ℝ))

theorem span (hn : 2 ≤ n) (hm : m = min n 150) : 0 < duration m := by
  unfold duration
  split <;> omega

theorem finish (hn : 2 ≤ n) (hm : m = min n 150) (F : ℕ → ℝ) :
    plot n m F (duration m) = F n := by
  have ht : (0:ℝ) < duration m := by exact_mod_cast span hn hm
  unfold plot
  rw [mul_comm, mul_div_cancel_right₀ _ ht.ne', at_nat]

private theorem gain (hn : 2 ≤ n) (hm : m = min n 150) (F H : ℕ → ℝ)
    (step : ∀ i, F (i+1) = F i+excess P (F i-H i))
    (inc : Monotone (fun i ↦ F i-H i)) (j : ℕ) :
    1000*n*excess P (plot n m F (stage m j)-plot n m H (stage m j)) ≤
      size m * (plot n m F (j+1)-plot n m F j) := by
  by_cases he : m = 150
  · rw [stage, ite_eq_left he]
    have ht : (0:ℝ) < duration m := by exact_mod_cast span hn hm
    have hx : (0:ℝ) ≤ j*n/(duration m:ℝ) := by positivity
    have hy : (j:ℝ)*n/duration m ≤ ((j+1:ℕ):ℝ)*n/duration m := by
      gcongr
      omega
    have h := backward F H step inc hx hy
    rw [← sub_div, ← sub_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ ht] at h
    unfold plot size
    push_cast at *
    linarith only [h]
  · have he' : duration m = n := by unfold duration; split <;> omega
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have e (U : ℕ → ℝ) (i : ℕ) : plot n m U i = U i := by
      unfold plot
      rw [he', mul_div_cancel_right₀ _ hp.ne', at_nat]
    rw [stage, ite_eq_right he, e, e, e, step, add_sub_cancel_left]
    simp [size, he']

theorem margin_nn (F H : ℕ → ℝ) (start : F 0 = H 0)
    (inc : Monotone (fun i ↦ F i-H i)) (n m j : ℕ) :
    0 ≤ plot n m F j - plot n m H j := by
  let x := (j:ℝ)*n/duration m
  let i := ⌊x⌋₊
  have h : 0 ≤ x-i := sub_nonneg.mpr (Nat.floor_le (by unfold x; positivity))
  have h0 : F 0-H 0 ≤ F i-H i := inc (Nat.zero_le i)
  have h1 : F i-H i ≤ F (i+1)-H (i+1) := inc (Nat.le_succ i)
  change 0 ≤ (F i+(x-i)*(F (i+1)-F i))-(H i+(x-i)*(H (i+1)-H i))
  rw [start, sub_self] at h0
  linarith only [mul_le_mul_of_nonneg_left h1 h, h0]

/-- Charge a cutoff at the marginal price of its endpoint. -/
theorem advance {L : Mixer} (hl : Monotone L)
    (hn : 2 ≤ n) (hm : m = min n 150) {F H : ℕ → ℝ}
    (step : ∀ i, F (i+1) = F i+excess P (F i-H i))
    (inc : Monotone (fun i ↦ F i-H i)) {j a : ℕ} {R S : ℕ → ℕ → ℕ}
    (row : advances m j a R S) (ha : m ≠ 150 → a ≤ size m)
    (cost : L (ask a) ≤ a*(plot n m F (stage m j)-plot n m H (stage m j)) +
      1000*n*excess P (plot n m F (stage m j)-plot n m H (stage m j)))
    (prev : price L R j ≤ unit*plot n m F j)
    (less : price L S (stage m j) ≤ unit*plot n m H (stage m j)) :
    price L R (j+1) ≤ unit*plot n m F (j+1) := by
  have hw := weighted row hl
  have hg := gain hn hm F H step inc j
  have hc := mul_le_mul_of_nonneg_left
    (cost.trans (add_le_add le_rfl hg)) (Nat.cast_nonneg (α := ℝ) unit)
  have hs := mul_le_mul_of_nonneg_left less (Nat.cast_nonneg (α := ℝ) a)
  have ht : (0:ℝ) < size m := by
    have h := span hn hm
    unfold size
    positivity
  by_cases he : m = 150
  · have hp := mul_le_mul_of_nonneg_left prev ht.le
    simp only [stage, ite_eq_left he] at hw hc hs
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < size m + (a:ℝ) by positivity)
    linarith only [hw,hc,hs,hp]
  · have hn' : (a:ℝ) ≤ size m := by exact_mod_cast ha he
    have hp := mul_le_mul_of_nonneg_left prev (sub_nonneg.mpr hn')
    simp only [stage, ite_eq_right he] at hw hc hs
    apply le_of_mul_le_mul_left _ ht
    linarith only [hw,hc,hs,hp]

end KUnitProphet.IID
