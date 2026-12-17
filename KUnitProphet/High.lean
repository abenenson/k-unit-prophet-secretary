module

public import KUnitProphet.TwoRank
public import KUnitProphet.Offline

/-!
# The upper tier of the two-period rule

Only offers strictly above the anchor cutoff can be high. If their mass
falls short of the target, every such offer is high.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

theorem cut_le_at {t : ℝ} (r : Coin) (x : ℝ) :
    (cut t 0 x : ℝ) ≤ cut t r x := by
  by_cases h : x = t
  · rw [h, cut_at, cut_at]; exact r.property.1
  · simp [cut, h]

theorem prob_mono (I : Instance n) {a b : ℝ → Coin}
    (h : ∀ x, (a x : ℝ) ≤ b x) (i : Fin n) :
    prob I a i ≤ prob I b i := (I i).toLaw.mean_mono fun x _ ↦ h x

namespace Two

variable {I : Instance n} {A : Anchor I 2}

/-- A highest-price tier with the indicated mass cap. Below the cap, all
positive premiums belong to the tier. -/
structure High (A : Anchor I 2) where
  u : ℝ
  r : Coin
  above : A.t ≤ u
  strict : A.t = u → r = 0
  upper : ∑ i, prob I (cut u r) i ≤ tier
  full : A.t < u → ∑ i, prob I (cut u r) i = tier

theorem high_exists (A : Anchor I 2) : Nonempty (High A) := by
  by_cases h : ∑ i, prob I (cut A.t 0) i ≤ tier
  · exact ⟨A.t, 0, le_rfl, fun _ ↦ rfl, h, fun e ↦ False.elim (lt_irrefl _ e)⟩
  let S := insert A.t (atoms I)
  let z := S.max' ⟨A.t, mem_insert_self ..⟩
  have hz : A.t ≤ z := le_max' S A.t (mem_insert_self ..)
  have ht (x) (hx : x ∈ atoms I) : x ≤ z := le_max' S x (mem_insert_of_mem hx)
  have hl : tier ≤ ∑ i, prob I (cut A.t 1) i := (lt_of_not_ge h).le.trans
    (sum_le_sum fun i _ ↦ prob_mono I (cut_le_at 1) i)
  have hu : ∑ i, prob I (cut z 0) i ≤ tier := by rw [prob_none I ht]; norm_num [tier]
  obtain ⟨u, htu, r, he⟩ := sweep I (fun p ↦ ∑ i, p i) (by fun_prop) hz hl hu
  refine ⟨u, r, htu.1, ?_, he.le, fun _ ↦ he⟩
  intro e
  subst u
  exact (h ((sum_le_sum (s := univ) fun i _ ↦ prob_mono I (cut_le_at r) i).trans_eq he)).elim

namespace High

variable (H : High A)

/-- Probability of a high offer, including its tie coin. -/
abbrev q := prob I (cut H.u H.r)

/-- Attained mass of the upper tier. -/
def mass := ∑ i, H.q i

theorem mem (i : Fin n) : H.q i ∈ Set.Icc (0 : ℝ) 1 := prob_mem I _ i

theorem mass_mem : H.mass ∈ Set.Icc (0 : ℝ) tier :=
  ⟨sum_nonneg fun i _ ↦ (H.mem i).1, H.upper⟩

theorem zero {x : ℝ} (hx : x ≤ A.t) : cut H.u H.r x = 0 := by
  rcases (hx.trans H.above).eq_or_lt with e | h
  · rw [e, cut_at, H.strict (le_antisymm H.above (e ▸ hx))]
  · exact cut_below _ h

theorem le_late {v : ℝ} (hv : v ≤ A.t) (r : Coin) (i : Fin n) :
    H.q i ≤ prob I (cut v r) i := by
  refine prob_mono I (fun x ↦ ?_) i
  rcases le_or_gt x A.t with h | h
  · rw [H.zero h]
    exact (cut v r x).property.1
  · rw [cut_above _ (hv.trans_lt h)]
    exact (cut H.u H.r x).property.2

/-- The part of a premium captured by a high mark. -/
def highPay (i : Fin n) := net I A.t (cut H.u H.r) i

theorem pay_nn (i : Fin n) : 0 ≤ H.highPay i := by
  apply Law.mean_nn
  intro x _
  rcases le_or_gt x A.t with h | h
  · rw [H.zero h]
    exact (mul_zero _).ge
  · exact mul_nonneg (sub_nonneg.mpr h.le) (cut ..).property.1

theorem pay_le (i : Fin n) : H.highPay i ≤ premium I A.t i := by
  apply Law.mean_mono
  intro x _
  rcases le_or_gt x A.t with h | h
  · rw [H.zero h]
    exact (mul_zero _).le.trans (le_max_right ..)
  · exact (mul_le_of_le_one_right (sub_nonneg.mpr h.le) (cut ..).property.2).trans
      (le_max_left ..)

theorem pay_eq (i : Fin n) :
    H.highPay i = (H.u-A.t)*H.q i + premium I H.u i := by
  unfold q prob premium
  rw [← Law.mean_mul, ← Law.mean_add]
  apply Law.mean_congr
  intro x _
  rcases lt_trichotomy x H.u with h | h | h
  · rw [cut_below _ h, max_eq_right (sub_nonpos.mpr h.le)]
    change (x - A.t)*0 = (H.u-A.t)*0 + 0
    ring
  · rw [h, sub_self, max_self, add_zero]
  · rw [cut_above _ h, max_eq_left (sub_nonneg.mpr h.le)]
    change (x - A.t)*1 = (H.u-A.t)*1 + _
    ring

end High
end Two

end KUnitProphet
