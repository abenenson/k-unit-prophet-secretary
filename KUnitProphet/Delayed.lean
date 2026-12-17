module

public import KUnitProphet.TwoDates
public import KUnitProphet.Charges
public import KUnitProphet.LateReach

/-!
# Calibration and reach of the delayed rule

The second test has a lower cutoff, with the expected capped count
calibrated to a prescribed value above the static utilization.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

namespace Two

variable {I : Instance n} {A : Anchor I 2} {H : High A}

/-- A calibrated late cutoff and its common tie probability. -/
structure Delayed (H : High A) where
  v : ℝ
  r : Coin
  floor : v ∈ Set.Icc (0 : ℝ) A.t
  cap : capped 2 univ (blend I (time H.mass) (cut H.u H.r) (cut v r)) = 2*b

theorem delayed_exists (H : High A) : Nonempty (Delayed H) := by
  let h := time H.mass
  let F (p : Fin n → ℝ) := capped 2 univ (fun i ↦ h*H.q i + (1-h)*p i)
  have hf : Continuous F := (continuous_countMean ..).comp
    (show Continuous (fun p : Fin n → ℝ ↦ fun i ↦ h*H.q i + (1-h)*p i) by fun_prop)
  have hl : 2*b ≤ F (prob I (cut 0 1)) := by
    have hc := capped_mix 2 H.time_mem (S := univ) (fun i _ ↦ H.mem i)
      (fun i _ ↦ prob_mem I (cut 0 1) i) (fun i _ ↦ H.le_late A.nonneg 1 i)
    have he : capped 2 univ (prob I (cut 0 1)) = 2 := by
      rw [prob_all, capped, countMean_one, card_univ, Fintype.card_fin, min_eq_left A.size]
      norm_num
    rw [he] at hc
    refine le_trans ?_ hc
    have hn := mul_nonneg H.time_mem.1 (capped_nn 2 (S := univ) fun i _ ↦ H.mem i)
    unfold b
    linarith only [hn, (time_bounds H.mass_mem).2]
  have hu : F (prob I (cut A.t 0)) ≤ 2*b := by
    have he (i) : H.q i ≤ A.p i := H.le_late le_rfl _ i
    have ha (i) : prob I (cut A.t 0) i ≤ A.p i := prob_mono I (cut_le_at _) i
    have hn (i) : h*H.q i + (1-h)*prob I (cut A.t 0) i ≤ A.p i := by
      have hh : h ∈ Set.Icc (0 : ℝ) 1 := H.time_mem
      linarith only [mul_le_mul_of_nonneg_left (he i) hh.1,
        mul_le_mul_of_nonneg_left (ha i) (sub_nonneg.mpr hh.2)]
    refine (capped_mono 2 (S := univ)
      (fun i _ ↦ mix_mem H.time_mem (H.mem i) (prob_mem I (cut A.t 0) i))
      (fun i _ ↦ A.mem i) (fun i _ ↦ hn i)).trans ?_
    rw [A.cap]
    norm_num [b]
    linarith [gamma_bounds.2]
  obtain ⟨v, hv, r, hc⟩ := sweep I F hf A.nonneg hl hu
  exact ⟨v, r, hv, hc⟩

namespace High

variable (H : High A)

/-- The unconditional early probability at a label. -/
def e (i : Fin n) := time H.mass * H.q i

theorem e_mem (i : Fin n) : H.e i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg H.time_mem.1 (H.mem i).1,
    (mul_le_of_le_one_left (H.mem i).1 H.time_mem.2).trans (H.mem i).2⟩

theorem subset_mass (S : Finset (Fin n)) :
    ∑ i ∈ S, H.e i ≤ time H.mass * H.mass := by
  rw [mass, mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (f := H.e) (subset_univ _) fun i _ _ ↦ (H.e_mem i).1

theorem early_bound (i : Fin n) :
    early H.mass ≤ acceptance 2 (univ.erase i) H.e := by
  refine le_trans ?_ (early_reach (S := univ.erase i) fun j _ ↦ H.e_mem j)
  have hn := sum_nonneg (s := univ.erase i) fun j _ ↦ (H.e_mem j).1
  unfold early
  linarith only [pow_le_pow_left₀ hn (H.subset_mass _) 2]

end High

namespace Delayed

variable (D : Delayed H)

/-- Total eligibility probabilities in both periods. -/
abbrev p := blend I (time H.mass) (cut H.u H.r) (cut D.v D.r)

theorem mem (i : Fin n) : D.p i ∈ Set.Icc (0 : ℝ) 1 :=
  mix_mem H.time_mem (H.mem i) (prob_mem I _ i)

theorem e_le (i : Fin n) : H.e i ≤ D.p i :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr H.time_mem.2) (prob_mem I _ i).1)

theorem late_bound (i : Fin n) :
    late H.mass ≤ lateChance 2 (univ.erase i) H.e D.p := by
  have hc : capped 2 univ D.p ≤ poissonCap 2 (21/10) :=
    D.cap.le.trans poisson_upper_point
  have hr := (calibration univ D.p 2 (21/10) (by decide)
    (fun j _ ↦ D.mem j) (by norm_num) hc).2
  rw [D.cap] at hr
  have ha : 2*b/(21/10) ≤ acceptance 2 (univ.erase i) D.p := by
    rw [acceptance_erase _ _ (mem_univ i)]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (D.mem i).1
      (countMean_nn (fun j _ ↦ D.mem j) (drop_nn 2)))
    linarith only [hr]
  have hn := sum_nonneg (s := univ.erase i) fun j _ ↦ (H.e_mem j).1
  have he := H.subset_mass (univ.erase i)
  refine le_trans ?_ (late_reach (S := univ.erase i) (fun j _ ↦ D.mem j)
    (fun j _ ↦ H.e_mem j) (fun j _ ↦ D.e_le j))
  unfold late
  linarith only [ha, he, pow_le_pow_left₀ hn he 2]

theorem blend_bound : time H.mass * capped 2 univ H.q +
    (1-time H.mass)*capped 2 univ (prob I (cut D.v D.r)) ≤ 2*b := by
  exact (capped_mix 2 H.time_mem (fun i _ ↦ H.mem i) (fun i _ ↦ prob_mem I _ i)
    (fun i _ ↦ H.le_late D.floor.2 D.r i)).trans_eq D.cap

end Delayed
end Two
end KUnitProphet
