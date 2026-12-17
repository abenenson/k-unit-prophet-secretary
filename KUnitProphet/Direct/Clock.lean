module

public import KUnitProphet.Direct.Reserve

/-!
# Finite late buckets

The endpoint for a pass includes the whole current bucket. The loss
estimate can use its full width or integrate over the relative ranks.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {n : ℕ}

/-- Length of the late period in both policies. -/
def duration : ℝ := 0.006

theorem duration_pos : 0 < duration := by norm_num [duration]

/-- One early bucket and N equal late buckets. -/
def clock (N : ℕ) (hN : 0 < N) : Law ℕ where
  support := range (N+1)
  mass := fun b ↦ if b = 0 then 1-duration else duration/N
  nonneg := by
    intro b _
    split
    · norm_num [duration]
    · exact div_nonneg duration_pos.le (by positivity)
  total := by
    rw [sum_range_succ']
    simp [mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]

theorem clock_late (N : ℕ) (hN : 0 < N) : late (clock N hN) = duration := by
  simp only [late, Law.mean, clock]
  rw [sum_range_succ']
  simp [bit, mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]

/-- Probability of landing in bucket b or any later bucket. -/
def width (D : Law ℕ) (b : ℕ) := D.mean fun c ↦ bit (b ≤ c)

theorem width_mem {N b : ℕ} (hN : 0 < N) (hb : 0 < b) :
    width (clock N hN) b ∈ Set.Icc (0:ℝ) duration :=
  ⟨Law.mean_nn _ fun _ _ ↦ bit_nn _,
    (Law.mean_mono _ fun _ _ ↦ bit_le (fun h ↦ hb.trans_le h)).trans_eq (clock_late N hN)⟩

theorem clock_through {N b : ℕ} (hN : 0 < N)
    (hm : b ∈ (clock N hN).support) (hb : 0 < b) :
    through (clock N hN) b = 1 - width (clock N hN) b + duration/N := by
  let D := clock N hN
  have he (c : ℕ) : bit (c ≤ b) = 1 - bit (b ≤ c) + bit (c = b) := by
    unfold bit
    split_ifs <;> norm_num1 <;> omega
  have hx : D.mean (fun c ↦ bit (c = b)) = duration/N := by
    simp [Law.mean, bit, mul_ite, sum_ite_eq', show b ∈ D.support from hm]
    simp [D, clock, hb.ne']
  simp only [through, he, Law.mean_add, Law.mean_sub, Law.mean_const, width]
  rw [hx]

/-- One early bucket and one late bucket. -/
abbrev single := clock 1 (by decide)

theorem single_date {b : ℕ} (hm : b ∈ single.support) (hb : 0 < b) : b = 1 := by
  have := mem_range.mp hm
  omega

theorem single_through : through single 1 = 1 := by
  simp [through, single, clock, Law.mean, sum_range_succ, bit]

theorem single_follow (r : Rank n) (i l : Fin n) :
    follow single 1 r i l = if r i < r l then duration else 0 := by
  simp [follow, single, clock, Law.mean, sum_range_succ, bit, mul_ite]

end KUnitProphet.Direct
