module

public import KUnitProphet.Schedule
public import Mathlib.Topology.UnitInterval

/-!
# Cutoffs on a finite price grid

Sweep the union of the supports. At the first bracketing price, the
intermediate value theorem chooses the common probability on its atom.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- The union of all atom sets. -/
def atoms (I : Instance n) := univ.biUnion fun i ↦ (I i).support

theorem mem_atoms {I : Instance n} {i : Fin n} {x : ℝ} (h : x ∈ (I i).support) :
    x ∈ atoms I := mem_biUnion.mpr ⟨i, mem_univ _, h⟩

/-- Accept above t and use the coin r at t. -/
def cut (t : ℝ) (r : Coin) (x : ℝ) : Coin :=
  if t < x then 1 else if x = t then r else 0

theorem cut_above {t x : ℝ} (r : Coin) (h : t < x) : cut t r x = 1 := by simp [cut, h]

theorem cut_below {t x : ℝ} (r : Coin) (h : x < t) : cut t r x = 0 := by
  simp [cut, h.not_gt, h.ne]

@[simp] theorem cut_at (t : ℝ) (r : Coin) : cut t r t = r := by simp [cut]

theorem cut_zero (t x : ℝ) : cut t 0 x = if t < x then 1 else 0 := by simp [cut]

theorem cut_one (t x : ℝ) : cut t 1 x = if t ≤ x then 1 else 0 := by
  rcases lt_trichotomy t x with h | rfl | h
  · simp [cut, h, h.le]
  · simp
  · simp [cut_below _ h, h.not_ge]

/-- Continuity on a single price atom, for the vector of eligibility probabilities. -/
theorem continuous_prob_cut (I : Instance n) (t : ℝ) :
    Continuous (fun r ↦ prob I (cut t r)) := by
  apply continuous_pi
  intro i
  unfold prob Law.mean
  apply continuous_finsetSum
  intro x _
  rcases lt_trichotomy x t with h | rfl | h
  · simp only [cut_below _ h]; exact continuous_const
  · simp only [cut_at]; fun_prop
  · simp only [cut_above _ h]; exact continuous_const

/-- A continuous statistic of the vector of eligibility probabilities attains
every target bracketed by the inclusive lower cutoff and the strict upper cutoff. -/
theorem sweep (I : Instance n) (F : (Fin n → ℝ) → ℝ) (hF : Continuous F)
    {a b y : ℝ} (hab : a ≤ b) (ha : y ≤ F (prob I (cut a 1)))
    (hb : F (prob I (cut b 0)) ≤ y) :
    ∃ t ∈ Set.Icc a b, ∃ r : Coin, F (prob I (cut t r)) = y := by
  let G := insert a (insert b (atoms I))
  let A := G.filter fun t ↦ t ∈ Set.Icc a b ∧ y ≤ F (prob I (cut t 1))
  have hA : A.Nonempty := ⟨a, mem_filter.mpr ⟨mem_insert_self .., ⟨le_rfl, hab⟩, ha⟩⟩
  let t := A.max' hA
  obtain ⟨_, ht, hu⟩ := mem_filter.mp (show t ∈ A from max'_mem A hA)
  have hl : F (prob I (cut t 0)) ≤ y := by
    rcases ht.2.eq_or_lt with e | h
    · exact e.symm ▸ hb
    let B := G.filter fun u ↦ t < u
    have hb' : b ∈ B := mem_filter.mpr ⟨by simp [G], h⟩
    let u := B.min' ⟨b, hb'⟩
    obtain ⟨huG, htu⟩ := mem_filter.mp (show u ∈ B from min'_mem B _)
    have hub : u ≤ b := min'_le B b hb'
    have e : prob I (cut t 0) = prob I (cut u 1) := by
      funext i
      apply Law.mean_congr
      intro x hx
      have he : t < x ↔ u ≤ x :=
        ⟨fun htx ↦ min'_le B x (mem_filter.mpr ⟨by simp [G, mem_atoms hx], htx⟩),
          fun hux ↦ htu.trans_le hux⟩
      simp only [cut_zero, cut_one, he]
    rw [e]
    by_contra! hy
    have hua : u ∈ A := mem_filter.mpr ⟨huG, ⟨ht.1.trans htu.le, hub⟩, hy.le⟩
    exact htu.not_ge (le_max' A u hua)
  have hc : Continuous (fun r ↦ F (prob I (cut t r))) := hF.comp (continuous_prob_cut I t)
  obtain ⟨r, _, hr⟩ := isPreconnected_univ.intermediate_value
    (Set.mem_univ (0 : Coin)) (Set.mem_univ (1 : Coin)) hc.continuousOn
    (show y ∈ Set.Icc _ _ from ⟨hl, hu⟩)
  exact ⟨t, ht, r, hr⟩

end KUnitProphet
