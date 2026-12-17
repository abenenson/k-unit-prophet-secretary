module

public import KUnitProphet.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equalizing a pair of trials

At fixed capped mean an unequal pair can be replaced with equal probabilities
while decreasing a secondary potential and never increasing the chance of
selecting a distinguished arrival. The two-trial argument follows the
optimization in N. Arnosti and W. Ma,
*Tight Guarantees for Static Threshold Policies in the Prophet Secretary Problem*,
[Operations Research 71 (2023)](https://doi.org/10.1287/opre.2022.2419),
[Appendix B.2](https://arxiv.org/pdf/2108.12893#page=34).
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

namespace Exchange

private theorem improve {p q r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hx : p + q ≤ r + r) (hy : p*q < r*r) :
    (2-r)^2 + (2-r)^2 < (2-p)^2 + (2-q)^2 := by
  have he : p + q + (r+r) ≤ 4 := by linarith [hp.2, hq.2, hr.2]
  linarith only [hy, mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hx)]

private theorem scalar {p q H J D E : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hne : p ≠ q) (hj : 0 ≤ J) (hjh : J ≤ H)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hde : J * D ≤ H * E) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1,
      (r+r-r*r)*H + r*r*J = (p+q-p*q)*H + p*q*J ∧
      (p+q-p*q)*D + p*q*E ≤ (r+r-r*r)*D + r*r*E ∧
      (2-r)^2 + (2-r)^2 < (2-p)^2 + (2-q)^2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)
  have h2 := (mul_le_of_le_one_left hq.1 hp.2).trans hq.2
  have hdif := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  obtain h0 | hH := (hj.trans hjh).eq_or_lt
  · have hJ : J = 0 := by linarith
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [← h0, hJ], ?_,
      improve hp hq ⟨zero_le_one, le_rfl⟩ (by linarith [hp.2, hq.2]) ?_⟩
    · linarith only [mul_nonneg h1 hd, mul_le_mul_of_nonneg_right h2 he]
    · nlinarith [hp.1, hq.1, hp.2, hq.2, sq_nonneg (1-p), sq_nonneg (1-q)]
  let f (r : ℝ) := (r+r-r*r)*H + r*r*J
  have hc : ContinuousOn f (Set.Icc 0 1) := by unfold f; fun_prop
  have hb : (p+q-p*q)*H + p*q*J ∈ Set.Icc (f 0) (f 1) := by
    unfold f
    constructor
    · have hu : 0 ≤ p+q-p*q := by linarith [hp.1, mul_le_of_le_one_left hq.1 hp.2]
      simpa using add_nonneg (mul_nonneg hu hH.le) (mul_nonneg (mul_nonneg hp.1 hq.1) hj)
    · linarith only [mul_nonneg h1 hH.le, mul_le_mul_of_nonneg_right h2 hj]
  obtain ⟨r, hr, hc⟩ := intermediate_value_Icc zero_le_one hc hb
  unfold f at hc
  have hy : p*q < r*r := by
    by_contra! hy
    have hu : 0 ≤ p+q-(r+r) := by
      apply nonneg_of_mul_nonneg_left _ hH
      linarith only [hc, mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hjh)]
    have hv : p+q-(r+r) ≤ p*q-r*r := by
      apply le_of_mul_le_mul_right _ hH
      linarith only [hc, mul_nonneg (sub_nonneg.mpr hy) hj]
    have hw : p + q + (r+r) ≤ 4 := by linarith [hp.2, hq.2, hr.2]
    linarith only [hdif, hv, mul_nonneg hu (sub_nonneg.mpr hw)]
  have hx : p+q ≤ r+r := by
    apply le_of_mul_le_mul_right _ hH
    linarith only [hc, mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hjh)]
  refine ⟨r, hr, hc, ?_, improve hp hq hr hx hy⟩
  apply le_of_mul_le_mul_right _ hH
  linarith only [congrArg (· * D) hc, mul_le_mul_of_nonneg_left hde (sub_nonneg.mpr hy.le)]

variable {ι : Type} [DecidableEq ι]

/-- Secondary objective on a fiber of fixed capped utilization. -/
def potential (S : Finset ι) (p : ι → ℝ) := ∑ i ∈ S, (2 - p i)^2

/-- Equalization preserves capped utilization and strictly improves the secondary
objective, including when both vacancy coefficients are zero. -/
theorem pair (k : ℕ) {S : Finset ι} {p : ι → ℝ} (hp : p ∈ Set.Icc 0 1)
    {a b : ι} (ha : a ∈ S) (hb : b ∈ S) (hne : p a ≠ p b) :
    ∃ q ∈ Set.Icc (0 : ι → ℝ) 1, capped k S q = capped k S p ∧
      acceptance k S q ≤ acceptance k S p ∧ potential S q < potential S p := by
  have hab : a ≠ b := fun he ↦ hne (congrArg p he)
  let T := (S.erase a).erase b
  have hT : insert a (insert b T) = S := by
    unfold T
    rw [insert_erase (mem_erase.mpr ⟨hab.symm, hb⟩), insert_erase ha]
  have hat : a ∉ T := by simp [T]
  have hbt : b ∉ T := notMem_erase _ _
  have hpt (i) (_ : i ∈ T) : p i ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1 i, hp.2 i⟩
  have hv (j : ℕ) : 0 ≤ vacancy k j := by unfold vacancy; split <;> simp
  have hm (j : ℕ) : vacancy k (j+1) ≤ vacancy k j := by
    unfold vacancy
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  obtain ⟨r, hr, hc, hd, he⟩ := scalar ⟨hp.1 a, hp.2 a⟩ ⟨hp.1 b, hp.2 b⟩ hne
    (countMean_nn hpt (fun j ↦ hv (j+1))) (countMean_mono hpt hm)
    (countMean_nn hpt (drop_nn k)) (countMean_nn hpt (fun j ↦ drop_nn k (j+1))) (slope hpt k)
  let q (i : ι) := if i = a ∨ i = b then r else p i
  have hqi (i) : q i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold q
    split
    · exact hr
    · exact ⟨hp.1 i, hp.2 i⟩
  have hq (i) (hi : i ∈ T) : q i = p i := by
    have hi' := mem_erase.mp hi
    simp [q, hi'.1, (mem_erase.mp hi'.2).1]
  have hqa : q a = r := by simp [q]
  have hqb : q b = r := by simp [q]
  refine ⟨q, ⟨fun i ↦ (hqi i).1, fun i ↦ (hqi i).2⟩, ?_, ?_, ?_⟩
  · rw [← hT, capped_pair q hat hbt hab, capped_pair p hat hbt hab, hqa, hqb]
    unfold capped
    simp only [countMean_congr hq]
    linarith only [hc]
  · rw [← hT, acceptance_pair q hat hbt hab, acceptance_pair p hat hbt hab, hqa, hqb]
    unfold acceptance
    simp only [countMean_congr hq]
    linarith only [hd]
  · have ht : potential T q = potential T p :=
      sum_congr rfl fun i hi ↦ by rw [hq i hi]
    unfold potential at ht ⊢
    rw [← hT, sum_insert (show a ∉ insert b T by simp [hat, hab]), sum_insert hbt,
      sum_insert (show a ∉ insert b T by simp [hat, hab]), sum_insert hbt, ht, hqa, hqb]
    linarith only [he]

end Exchange

end KUnitProphet
