module

public import KUnitProphet.Vacancy

/-!
# An independently thinned pool of optional offers

Static eligibility and optional eligibility are disjoint types. The
actual coin uses their sum only if the capacity guard permits a filler.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

namespace Anchor

variable {k : ℕ} {I : Instance n} {A : Anchor I k}

/-- A thinned optional class, disjoint from the static class. -/
structure Pool (A : Anchor I k) where
  extra : ℝ → Coin
  fit : ∀ x, (cut A.t A.r x : ℝ) + extra x ≤ 1
  floor : ∀ x, x < A.width → (extra x : ℝ) = 0

namespace Pool

variable (P : Pool A)

/-- The unrestricted late test. -/
def both (x : ℝ) : Coin :=
  ⟨(cut A.t A.r x : ℝ) + P.extra x, add_nonneg (cut ..).property.1 (P.extra x).property.1,
    P.fit x⟩

/-- Filler probability before restricting the dates. -/
abbrev q := prob I P.extra

theorem mem (i : Fin n) : P.q i ∈ Set.Icc (0 : ℝ) 1 := prob_mem I _ i

theorem both_prob (i : Fin n) : prob I P.both i = A.p i + P.q i :=
  Law.mean_add _ _ _

theorem both_price (i : Fin n) :
    net I 0 (cut A.t A.r) i + A.width * P.q i ≤ net I 0 P.both i := by
  unfold net q prob
  rw [← Law.mean_mul, ← Law.mean_add]
  apply Law.mean_mono
  intro x _
  simp only [both, sub_zero, mul_add]
  rcases lt_or_ge x A.width with h | h
  · rw [P.floor x h, mul_zero, mul_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (P.extra x).property.1)

end Pool

/-- Any strictly positive mass up to a third of a square root of capacity
can be supplied by a common thinning coin on the filler band. -/
theorem pool_exists (A : Anchor I k) (ht : A.Tight) (h : 2*A.width ≤ A.t)
    {m : ℝ} (hm : 0 < m) (hu : m ≤ Real.sqrt k/3) :
    ∃ P : Pool A, ∑ i, P.q i = m := by
  have hl := hu.trans (A.supply_lower ht h)
  have hs := hm.trans_le hl
  let r := m / A.supply
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨(div_pos hm hs).le, (div_le_one hs).mpr hl⟩
  let d (x : ℝ) := (A.lowerTest x : ℝ) - cut A.t A.r x
  have hd (x) : 0 ≤ d x :=
    sub_nonneg.mpr (cut_order (sub_lt_self _ (A.width_pos ht)) 1 A.r x)
  have hf (x) : (cut A.t A.r x : ℝ) + r*d x ≤ 1 := by
    have he := mul_le_of_le_one_left (hd x) hr.2
    unfold d at *
    linarith only [he, (A.lowerTest x).property.2]
  let a (x : ℝ) : Coin := ⟨r*d x, mul_nonneg hr.1 (hd x), by
    linarith only [hf x, (cut A.t A.r x).property.1]⟩
  have ha (x) (hx : x < A.width) : (a x : ℝ) = 0 := by
    have e : x < A.t - A.width := by linarith
    have e' : x < A.t := by linarith [A.width_nn]
    simp [a, d, lowerTest, cut_below _ e, cut_below _ e']
  let P : Pool A := ⟨a, hf, ha⟩
  refine ⟨P, ?_⟩
  have he (i) : P.q i = r * (prob I A.lowerTest i - A.p i) := by
    change (I i).toLaw.mean (fun x ↦ r*d x) = _
    unfold d
    rw [Law.mean_mul, Law.mean_sub]
    rfl
  simp_rw [he, ← mul_sum]
  exact div_mul_cancel₀ _ hs.ne'

end Anchor
end KUnitProphet
