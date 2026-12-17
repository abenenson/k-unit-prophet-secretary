module

public import KUnitProphet.Direct.Clock
import Mathlib.Data.Fin.Rev

/-!
# The single late bucket

The relative rank of a candidate supplies the extra factor 1/(L+1)
in the factorial bound for the strict suffix.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {n k : ℕ}

theorem rank_failure (L j : ℕ) :
    1 - rankPay L j ≤ ((L+1).factorial:ℝ)⁻¹ * j.descFactorial L := by
  have hf : (0:ℝ) < (L+1).factorial := by positivity
  rw [rankPay, ← div_eq_inv_mul]
  rcases lt_trichotomy j L with h | rfl | h
  · rw [min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast h)), sub_self]
    positivity
  · rw [min_eq_right ((div_le_one (by positivity)).mpr (by linarith)),
      Nat.descFactorial_self, Nat.factorial_succ]
    push_cast
    have : 0 < (j.factorial:ℝ) := by positivity
    field_simp
    linarith
  · have he : (L+1).descFactorial L = (L+1).factorial := by
      simpa using Nat.factorial_mul_descFactorial (Nat.le_succ L)
    refine le_trans (sub_le_self _ (le_min zero_le_one (by positivity))) ((one_le_div hf).mpr ?_)
    exact_mod_cast he.ge.trans (Nat.descFactorial_le L h)

theorem rank_tail (L : ℕ) {S : Finset (Fin n)} {p : Fin n → ℝ}
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) :
    1 - acceptance L S p ≤ (∑ i ∈ S, p i)^L / (L+1).factorial := by
  have he := countMean_mono hp (rank_failure L)
  rw [countMean_sub, countMean_const, countMean_mul] at he
  have hm (r : ℕ) : factorialMoment S p r ≤ (∑ i ∈ S, p i)^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ']
      exact (fm_step hp r).trans (mul_le_mul_of_nonneg_left ih
        (sum_nonneg fun i hi ↦ (hp i hi).1))
  rw [div_eq_inv_mul]
  exact he.trans (mul_le_mul_of_nonneg_left (hm L) (by positivity))

theorem reverse_rank (i : Fin n) (p : Fin n → ℝ) (L : ℕ) :
    (uniform fun r : Rank n ↦ countMean (univ.erase i)
      (fun l ↦ follow single 1 r i l * p l) (vacancy L)) =
    acceptance L (univ.erase i) (fun l ↦ duration * p l) := by
  have he := rank_average (fun _ ↦ 0) (fun l ↦ duration * p l)
    (notMem_erase i univ) (vacancy L)
  simp only [zero_add, integral_vacancy] at he
  rw [← he, ← uniform_reindex (Equiv.mulLeft (Fin.revPerm (n := n)))
    (fun r : Rank n ↦ countMean (univ.erase i)
      (fun l ↦ if r l < r i then duration * p l else 0) (vacancy L))]
  congr 1
  funext r
  congr 1
  funext l
  simp [single_follow, ite_mul, Equiv.Perm.mul_apply, Fin.revPerm, Fin.rev_lt_rev]

/-- Uniform suffix bound for a row with upper capacity u and threshold L. -/
def smallTail (u L : ℕ) := (duration*((u:ℝ)+1))^L / (L+1).factorial

/-- A tagged filler is earlier than all L late rivals with probability
1/(L+1) conditional on the subset being late. This rank factor enters
the estimate via the finite permutation identity for vacancy. -/
theorem single_tail {u L : ℕ} (hk : k ≤ u) (hl : 1 ≤ L) :
    Tail single (fun _ ↦ L-1) k (smallTail u L) := by
  intro n i p hp hm b h hb
  obtain rfl := single_date h hb
  have he (q : ℕ) : bit (L-1 < q) = 1 - vacancy L q := by
    unfold bit vacancy
    split_ifs <;> norm_num1 <;> omega
  simp only [he, countMean_sub, countMean_const, uniform_sub, uniform_const, reverse_rank]
  have hd : duration ≤ 1 := by norm_num [duration]
  refine (rank_tail L (p := fun l ↦ duration * p l) fun l _ ↦
    ⟨mul_nonneg duration_pos.le (hp l).1,
      (mul_le_of_le_one_left (hp l).1 hd).trans (hp l).2⟩).trans ?_
  rw [← mul_sum]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg duration_pos.le
    (sum_nonneg fun l _ ↦ (hp l).1)) (mul_le_mul_of_nonneg_left
      (hm.trans (add_le_add_left (Nat.cast_le.mpr hk) _)) duration_pos.le) _) (by positivity)

end KUnitProphet.Direct
