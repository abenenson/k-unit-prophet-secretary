module

public import KUnitProphet.ThinningGain

/-!
# Thinning the cheap eligible offers

A common probability mixes the high-only test with the static cutoff.
Only cheap qualifying types are removed.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n k : ℕ}

namespace Anchor

variable {I : Instance n} {A : Anchor I k}

/-- A thinned test between the anchor and the high-only rule. Removal mass
is spread across labels, so each tagged label sees enough other removals. -/
structure Trim (A : Anchor I k) where
  test : ℝ → Coin
  lower : ∀ x, (A.upper x : ℝ) ≤ test x
  upper : ∀ x, (test x : ℝ) ≤ cut A.t A.r x
  mass : (∑ i, (A.p i - prob I test i)) = Real.sqrt k / 40
  spread : ∀ i, A.p i - prob I test i ≤ Real.sqrt k / 200

theorem trim_exists (A : Anchor I k) (ht : A.Tight) (hk : 576 ≤ k)
    (h : A.t ≤ 2*A.width) (ho : Real.sqrt k / 4 ≤ overflow k univ A.p) :
    Nonempty (Trim A) := by
  let M := ∑ i, (A.p i - prob I A.upper i)
  have hx := large_sqrt hk
  have hm : 9*Real.sqrt k / 40 ≤ M := by
    have hc := capped_mono k (S := univ) (fun i _ ↦ prob_mem I A.upper i)
      (fun i _ ↦ A.mem i) (fun i _ ↦ A.upper_le ht h i)
    have hu := A.upper_overflow ht h
    unfold overflow at ho hu
    unfold M
    rw [sum_sub_distrib]
    linarith only [hu, ho, hc, hx]
  have hm' : 5 ≤ M := by linarith
  have hm0 : 0 < M := by linarith
  let r := (Real.sqrt k / 40) / M
  have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold r; positivity, (div_le_one hm0).mpr (by linarith)⟩
  let a (x : ℝ) : Coin := ⟨r*A.upper x + (1-r)*cut A.t A.r x,
    mix_mem hr (A.upper x).property (cut A.t A.r x).property⟩
  have hd (i) : A.p i - prob I a i = r * (A.p i - prob I A.upper i) := by
    change A.p i - (I i).toLaw.mean
      (fun x ↦ r*A.upper x + (1-r)*cut A.t A.r x) = _
    rw [Law.mean_add, Law.mean_mul, Law.mean_mul]
    unfold p prob
    ring
  have hl (x) : (A.upper x : ℝ) ≤ cut A.t A.r x :=
    cut_order (by linarith [A.width_pos ht] : A.t < 4*A.width) A.r 0 x
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro x
    change _ ≤ r*A.upper x + (1-r)*cut A.t A.r x
    nlinarith [hl x, hr.2]
  · intro x
    change r*A.upper x + (1-r)*cut A.t A.r x ≤ _
    nlinarith [hl x, hr.1]
  · simp only [hd, ← mul_sum]
    exact div_mul_cancel₀ _ hm0.ne'
  · intro i
    rw [hd]
    refine (mul_le_of_le_one_right hr.1 ?_).trans ?_
    · linarith only [(A.mem i).2, (prob_mem I A.upper i).1]
    · exact (div_le_iff₀ hm0).mpr (by nlinarith)

namespace Trim

variable (T : Trim A)

theorem prob_le (i : Fin n) : prob I T.test i ≤ A.p i := prob_mono I T.upper i

theorem removed (i : Fin n) : Real.sqrt k/50 ≤
    ∑ j ∈ univ.erase i, (A.p j - prob I T.test j) := by
  have he := sum_erase_add univ (fun j ↦ A.p j - prob I T.test j) (mem_univ i)
  linarith only [he, T.mass, T.spread i]

theorem price_lower (i : Fin n) :
    net I 0 A.upper i ≤ net I 0 T.test i := by
  apply Law.mean_mono
  intro x hx
  exact mul_le_mul_of_nonneg_left (T.lower x) (by simpa using (I i).value_nonneg _ hx)

/-- Every deletion has price at most four band widths. -/
theorem price_loss (i : Fin n) : net I 0 (cut A.t A.r) i - net I 0 T.test i ≤
    4*A.width * (A.p i - prob I T.test i) := by
  unfold p prob net
  rw [← Law.mean_sub, ← Law.mean_sub, ← Law.mean_mul]
  apply Law.mean_mono
  intro x _
  rw [← mul_sub, sub_zero]
  rcases le_or_gt x (4*A.width) with h | h
  · exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (T.upper x))
  · have he : (cut A.t A.r x : ℝ) = T.test x := by
      have h1 := T.lower x
      rw [Anchor.upper, cut_above _ h] at h1
      exact le_antisymm ((cut A.t A.r x).property.2.trans h1) (T.upper x)
    rw [he, sub_self, mul_zero, mul_zero]

end Trim
end Anchor
end KUnitProphet
