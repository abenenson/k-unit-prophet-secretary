module

public import KUnitProphet.Direct.Bands

/-!
# A common veto on inexpensive static offers

For a cheap cutoff, reject a fraction of qualifying offers close to
that price. Apply calibration again to the remaining eligibility flags.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {n k : ℕ} {I : Instance n} {A : Anchor I k}

/-- A test preserving all high offers and removing the specified mass below them. -/
structure Veto (A : Anchor I k) where
  test : ℝ → Coin
  lower : ∀ x, (high A x : ℝ) ≤ test x
  upper : ∀ x, (test x : ℝ) ≤ cut A.t A.r x
  removed : (∑ i, (A.p i - prob I test i)) = 0.008 * Real.sqrt k

theorem veto_exists (h : Narrow A) (hc : k*A.t ≤ 0.375*A.L) : Nonempty (Veto A) := by
  have hk := A.pos
  obtain ⟨r,hr,hm⟩ := fraction (by positivity) (veto_supply h hc)
  let a (x : ℝ) : Coin := ⟨r*high A x + (1-r)*cut A.t A.r x,
    mix_mem hr (high A x).property (cut A.t A.r x).property⟩
  have hd (i) : A.p i - prob I a i = r * (A.p i - prob I (high A) i) := by
    change A.p i - (I i).toLaw.mean
      (fun x ↦ r*high A x + (1-r)*cut A.t A.r x) = _
    rw [Law.mean_add, Law.mean_mul, Law.mean_mul]
    unfold Anchor.p prob
    ring
  refine ⟨a, ?_, ?_, (sum_congr rfl fun i _ ↦ hd i).trans hm⟩
  · intro x
    change _ ≤ r*high A x + (1-r)*cut A.t A.r x
    nlinarith [high_le h x, hr.2]
  · intro x
    change r*high A x + (1-r)*cut A.t A.r x ≤ _
    nlinarith [high_le h x, hr.1]

namespace Veto

variable (V : Veto A)

/-- Capped count sacrificed by thinning. -/
def loss := k*gamma k - capped k univ (prob I V.test)

theorem loss_mem (h : Narrow A) :
    V.loss ∈ Set.Icc (0.0024 * Real.sqrt k) (0.008 * Real.sqrt k) := by
  have he := cap_drop k (S := univ) (fun i _ ↦ A.mem i) (fun i _ ↦ prob_mem I V.test i)
    (fun i _ ↦ prob_mono I V.upper i)
  rw [A.cap, V.removed] at he
  refine ⟨le_trans ?_ he.1,he.2⟩
  change _ ≤ 0.008*Real.sqrt k * free A
  linarith only [mul_le_mul_of_nonneg_left (free_lower A h.two) (Real.sqrt_nonneg k)]

theorem premium_loss (i : Fin n) :
    premium I A.t i - net I A.t V.test i ≤
      10*A.width * (A.p i - prob I V.test i) := by
  rw [← net_cut I A.t A.r i]
  unfold Anchor.p prob net
  rw [← Law.mean_sub, ← Law.mean_sub, ← Law.mean_mul]
  apply Law.mean_mono
  intro x _
  rw [← mul_sub]
  rcases le_or_gt x (A.t+10*A.width) with h | h
  · exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (V.upper x))
  · have he : (cut A.t A.r x : ℝ) = V.test x := by
      have h₁ := V.lower x
      rw [high, cut_above _ h] at h₁
      exact le_antisymm ((cut A.t A.r x).property.2.trans h₁) (V.upper x)
    rw [he, sub_self, mul_zero, mul_zero]

theorem tag (h : Narrow A) (i : Fin n) :
    (gamma k + 0.7*V.loss/k) * premium I A.t i - 10*A.width * (A.p i - prob I V.test i) ≤
      net I A.t V.test i * acceptance k (univ.erase i) (prob I V.test) := by
  have hl := V.loss_mem h
  have hd : 0 ≤ V.loss := le_trans (by positivity) hl.1
  have ha := (acceptance_gain h.two (S := univ) (fun j _ ↦ prob_mem I V.test j) hd hl.2
    (by unfold loss; ring)).trans
    (erase_rank_le k (fun j _ ↦ prob_mem I V.test j) (mem_univ i))
  let a := acceptance k (univ.erase i) (prob I V.test)
  have hu : a ≤ 1 := (countMean_mono (S := univ.erase i) (fun j _ ↦ prob_mem I V.test j)
    (fun j ↦ min_le_left (1:ℝ) (k/(j+1:ℝ)))).trans_eq (countMean_const ..)
  have hn : 0 ≤ a := le_trans
    (add_nonneg (gamma_pos A.pos).le (by positivity)) ha
  have hp := mul_le_mul_of_nonneg_right (V.premium_loss i) hn
  have he := mul_le_of_le_one_right (mul_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) h.pos.le)
    (sub_nonneg.mpr (prob_mono I V.upper i))) hu
  unfold a at hp he
  linarith only [hp,he,mul_le_mul_of_nonneg_right ha (premium_nn I A.t i)]

theorem gain (h : Narrow A) (hc : k*A.t ≤ 0.375*A.L) :
    0.22*A.width*Real.sqrt k ≤ 0.7*V.loss/k * upside A - A.t*V.loss -
      10*A.width*(0.008*Real.sqrt k) := by
  have hk := A.pos
  have hl := (V.loss_mem h).1
  have hd : 0 ≤ V.loss := le_trans (by positivity) hl
  have hb : 125*A.width ≤ 0.7*upside A/k - A.t := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith only [hc, decompose A, A.width_mul]
  have he : 0.7*V.loss/k * upside A - A.t*V.loss = (0.7*upside A/k - A.t) * V.loss := by ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hb hd, mul_le_mul_of_nonneg_left hl h.pos.le]

theorem payoff (h : Narrow A) (hc : k*A.t ≤ 0.375*A.L) :
    gamma k * A.L + 0.22 * A.width * Real.sqrt k ≤ (static V.test).reward I k := by
  have ht := sum_le_sum (s := univ) fun i _ ↦ V.tag h i
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, V.removed] at ht
  rw [static_reward I k A.t, decompose]
  have hg := V.gain h hc
  unfold loss upside at *
  linarith only [ht,hg]

end Veto

/-- With at most three eighths of the price envelope at the cutoff,
a value-dependent static veto suffices. -/
theorem veto_case (h : Narrow A) (hc : k*A.t ≤ 0.375*A.L) : Wins I k := by
  obtain ⟨V⟩ := veto_exists h hc
  refine enough_gain A (static V.test) (le_trans ?_ (V.payoff h hc))
  linarith only [mul_nonneg h.pos.le (Real.sqrt_nonneg k)]

end KUnitProphet.Direct
