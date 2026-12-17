module

public import KUnitProphet.Cases
public import KUnitProphet.Ledger

/-!
# A finite clock for the moving reserve

Use one early bucket and k+1 equal buckets in the final interval.
The guard budgets the static mean remaining at the start of a bucket,
plus a buffer of one twelfth the square root of capacity.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n k : ℕ}

namespace Reserve

/-- Length of the final interval. -/
def δ : ℝ := 1 / 2^30

theorem δ_pos : 0 < δ := by norm_num [δ]

/-- Bucket zero is early. Positive buckets have identical masses. -/
def clock (k : ℕ) : Law ℕ where
  support := range (k+2)
  mass := fun b ↦ if b = 0 then 1-δ else δ/(k+1)
  nonneg := by
    intro b _
    split
    · norm_num [δ]
    · exact div_nonneg δ_pos.le (by positivity)
  total := by
    rw [sum_range_succ']
    simp [mul_div_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)]

theorem clock_late (k : ℕ) : (clock k).mean (fun b ↦ bit (0 < b)) = δ := by
  unfold Law.mean
  simp only [clock]
  rw [sum_range_succ']
  simp [bit, mul_div_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)]

/-- Probability of a date at or after b. -/
def tail (k b : ℕ) := (clock k).mean fun c ↦ bit (b ≤ c)

/-- Probability of a date strictly after b. -/
def later (k b : ℕ) := (clock k).mean fun c ↦ bit (b < c)

theorem tail_nn (k b : ℕ) : 0 ≤ tail k b := Law.mean_nn _ fun _ _ ↦ bit_nn _

theorem later_nn (k b : ℕ) : 0 ≤ later k b := Law.mean_nn _ fun _ _ ↦ bit_nn _

theorem tail_le {b : ℕ} (hb : 0 < b) : tail k b ≤ δ :=
  (Law.mean_mono _ fun c _ ↦ bit_le (fun h : b ≤ c ↦ hb.trans_le h)).trans_eq (clock_late _)

theorem later_le (k b : ℕ) : later k b ≤ δ :=
  (Law.mean_mono _ fun c _ ↦ bit_le (fun h : b < c ↦ (Nat.zero_le _).trans_lt h)).trans_eq
    (clock_late _)

theorem bucket_gap {b : ℕ} (hb : 0 < b) :
    (tail k b - later k b)*k ≤ δ := by
  have he (c : ℕ) : bit (b ≤ c) - bit (b < c) = bit (c = b) := by
    unfold bit
    split_ifs <;> norm_num1
    all_goals omega
  have hm : tail k b - later k b ≤ δ/((k:ℝ)+1) := by
    rw [tail, later, ← Law.mean_sub]
    simp only [he]
    simp only [Law.mean, bit, mul_ite, mul_one, mul_zero, sum_ite_eq', clock, hb.ne',
      ↓reduceIte]
    split
    · exact le_rfl
    · exact div_nonneg δ_pos.le (by positivity)
  refine (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans ?_
  have hd := δ_pos
  field_simp
  linarith

variable {I : Instance n} (R : Reserve I k)

/-- Mean static count. -/
def demand := ∑ i, R.A.p i

/-- Guard threshold at the left endpoint of the bucket. -/
def limit (b : ℕ) := tail k b * R.demand + buffer k

theorem demand_nn : 0 ≤ R.demand := sum_nonneg fun i _ ↦ (R.A.mem i).1

theorem limit_nn (b : ℕ) : 0 ≤ R.limit b := add_nonneg
  (mul_nonneg (tail_nn ..) R.demand_nn) (by unfold buffer; positivity)

theorem buf_ge (hk : 576 ≤ k) : 2 ≤ buffer k := by
  unfold buffer
  linarith [Anchor.large_sqrt hk]

theorem buf_sq (k : ℕ) : buffer k ^ 2 = (k:ℝ) / 144 := by
  rw [buffer, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- The reserve guard refers only to the sampled bucket and current capacity. -/
def gate := R.P.guarded (clock k) (protect R.limit)

/-- Independent marked price and date laws for the reserve comparison. -/
abbrev laws := R.P.trials (clock k)

end Reserve
end KUnitProphet
