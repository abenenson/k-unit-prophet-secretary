module

public import KUnitProphet.LateLoss

/-!
# The short final window below the reserve switch

Keep the anchor in the first bucket. At the end extend its test to a
thinned pool with expected size one fifth.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

theorem twoGate_same (I : Instance n) (k : ℕ) {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (a : ℝ → Coin) : (twoGate h hh a a).reward I k = (static a).reward I k := by
  let π : Policy n := fun _ _ _ x ↦ a x
  have e (d : Fin n → ℕ) : (twoGate h hh a a).policy d = π := by
    funext u l i x
    simp [Gate.policy, twoGate, scheduled, π]
  have f (d : Fin n → ℕ) : (static a).policy d = π := rfl
  simp only [Gate.reward, e, f, joint_const]

namespace Anchor

variable {k : ℕ} {I : Instance n} {A : Anchor I k} {h : ℝ}

namespace Pool

variable (P : Pool A)

theorem blend_eq (i : Fin n) : blend I h (cut A.t A.r) P.both i =
    A.p i + (1-h)*P.q i := by
  rw [blend, P.both_prob]
  unfold p
  ring

private theorem short_label (hk : 2 ≤ k) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∑ i, P.q i = 1/5) (i : Fin n) :
    net I 0 (cut A.t A.r) i * lateChance k (univ.erase i) (fun j ↦ h*A.p j) A.p +
      A.width * P.q i * (1/40 - (1-h)/5) - net I 0 (cut A.t A.r) i * ((1-h)/5) ≤
    net I 0 P.both i * lateChance k (univ.erase i) (fun j ↦ h*A.p j)
      (blend I h (cut A.t A.r) P.both) := by
  let e (j) := h*A.p j
  let q := blend I h (cut A.t A.r) P.both
  let S := univ.erase i
  have h₀ := sub_nonneg.mpr hh.2
  have he (j) (_ : j ∈ S) : e j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hh.1 (A.mem j).1, (mul_le_of_le_one_left (A.mem j).1 hh.2).trans (A.mem j).2⟩
  have hp (j) (_ : j ∈ S) := A.mem j
  have hq (j) (_ : j ∈ S) : q j ∈ Set.Icc (0 : ℝ) 1 :=
    mix_mem hh (A.mem j) (prob_mem I P.both j)
  have hle (j) : A.p j ≤ q j := by
    rw [show q j = _ from P.blend_eq j]
    exact le_add_of_nonneg_right (mul_nonneg h₀ (P.mem _).1)
  have her (j) (_ : j ∈ S) : e j ≤ A.p j := mul_le_of_le_one_left (A.mem j).1 hh.2
  have hs : ∑ j ∈ S, (q j - A.p j) ≤ (1-h)/5 := by
    refine (sum_le_univ_sum_of_nonneg (fun j ↦ sub_nonneg.mpr (hle j))).trans ?_
    unfold q
    simp only [P.blend_eq, add_sub_cancel_left, ← mul_sum, hm]
    exact le_of_eq (by ring)
  have hd := (late_loss k he hp hq (fun j _ ↦ hle j)).trans hs
  have hr := (A.vacancy_prob hk).trans ((vacancy_erase k (fun j _ ↦ A.mem j)
    (mem_univ i)).trans (late_ge_final k he hp her))
  have hnn : 0 ≤ lateChance k S e q := by
    refine le_trans ?_ (late_ge_final k he hq (fun j hj ↦ (her j hj).trans (hle j)))
    exact countMean_nn hq fun j ↦ by unfold vacancy; split <;> simp
  have hn : 1/40 - (1-h)/5 ≤ lateChance k S e q := by linarith only [hr, hd]
  have ht := mul_le_mul_of_nonneg_right (P.both_price i) hnn
  have h1 := mul_le_mul_of_nonneg_left hd (net_zero_nn I (cut A.t A.r) i)
  have h2 := mul_le_mul_of_nonneg_left hn (mul_nonneg A.width_nn (P.mem i).1)
  unfold e q S at ht h1 h2
  linarith only [ht, h1, h2]

theorem short_reward (hk : 2 ≤ k) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∑ i, P.q i = 1/5) :
    A.gate.reward I k + (1-h)/5 * (A.width*(1/40 - (1-h)/5) - A.L*(1-h)) ≤
      (twoGate h hh (cut A.t A.r) P.both).reward I k := by
  have he : blend I h (cut A.t A.r) (cut A.t A.r) = A.p := by
    funext j
    unfold blend p
    ring
  rw [gate, ← twoGate_same I k hh, twoGate_reward hh I k 0,
    twoGate_reward hh I k 0, he, zero_mul, zero_mul, zero_add, zero_add,
    sum_add_distrib, sum_add_distrib, add_assoc]
  apply add_le_add le_rfl
  rw [← mul_sum, ← mul_sum]
  have hl := sum_le_sum (s := univ) fun i _ ↦ P.short_label hk hh hm i
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hm, ← sum_mul] at hl
  have hs := sub_nonneg.mpr hh.2
  have hu := mul_le_mul_of_nonneg_right A.price_le (sq_nonneg (1-h))
  unfold p at *
  linarith only [mul_le_mul_of_nonneg_left hl hs, hu]

end Pool

theorem short_lower (A : Anchor I k) (ht : A.Tight) (hk : k < 576)
    (hf : 2*A.width ≤ A.t) : Achieves I k := by
  have hx := sqrt_ge_one ht.two
  obtain ⟨P, hm⟩ := A.pool_exists ht hf (show (0:ℝ) < 1/5 by norm_num) (by linarith)
  let d := 1 / (160000 * (k:ℝ))
  have hl : (1 : ℝ) ≤ k := by exact_mod_cast A.pos
  have hu : (k : ℝ) ≤ 576 := by exact_mod_cast hk.le
  have hd : 0 < d := by unfold d; positivity
  have he : d ≤ 1/10000 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hh : 1-d ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht₁ : A.L*d = A.width/80 := by
    rw [← A.width_mul]
    unfold d
    field_simp
    ring
  have ht₂ : Real.sqrt k / (2*10^12) ≤ d/500 := by
    have hc : Real.sqrt k ≤ 24 := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg k)]
    unfold d
    field_simp
    linarith only [mul_le_mul hc hu (Nat.cast_nonneg _) (by norm_num)]
  have hb : A.width/100 ≤ A.width*(1/40-d/5) - A.L*d := by
    linarith only [mul_le_mul_of_nonneg_left he A.width_nn, A.width_nn, ht₁]
  have hr := P.short_reward ht.two hh hm
  rw [sub_sub_cancel] at hr
  apply A.via_gain ht.two _
  refine (add_le_add A.lower ?_).trans hr
  linarith only [mul_le_mul_of_nonneg_left ht₂ A.width_nn, mul_le_mul_of_nonneg_left hb hd.le]

end Anchor
end KUnitProphet
