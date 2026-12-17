module

public import KUnitProphet.Schedule

/-!
# A two-bucket reward identity

Both periods use one common test per bucket, with fresh coins at
each observation. Either period may have length zero.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Early and late buckets with probabilities h and 1-h. -/
def twoDates (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1) : Law ℕ where
  support := {0,1}
  mass := fun b ↦ if b = 0 then h else 1-h
  nonneg := by intro b _; split; exact hh.1; exact sub_nonneg.mpr hh.2
  total := by simp

/-- A two-period gate. -/
def twoGate (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1) (a c : ℝ → Coin) :=
  scheduled (twoDates h hh) (fun b ↦ if b = 0 then a else c)

variable {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)

@[simp] theorem twoDates_mean (f : ℕ → ℝ) :
    (twoDates h hh).mean f = h * f 0 + (1-h) * f 1 := by
  simp [Law.mean, twoDates]

@[simp] theorem twoGate_card (a c : ℝ → Coin) :
    (twoGate h hh a c).dates.support.card = 2 := card_pair (by decide : (0 : ℕ) ≠ 1)

/-- Total probability of eligibility at each label. -/
def blend (I : Instance n) (h : ℝ) (a c : ℝ → Coin) (i : Fin n) :=
  h*prob I a i + (1-h)*prob I c i

/-- Vacancy for a late eligible label, with unconditional early masses e
and total masses p. -/
def lateChance (k : ℕ) (S : Finset (Fin n)) (e p : Fin n → ℝ) :=
  ∫ z in (0 : ℝ)..1, countMean S (fun j ↦ e j + z*(p j-e j)) (vacancy k)

theorem twoGate_reward (I : Instance n) (k : ℕ) (t : ℝ) (a c : ℝ → Coin) :
    (twoGate h hh a c).reward I k = t * capped k univ (blend I h a c) +
      ∑ i, (h * (net I t a i * acceptance k (univ.erase i) (fun j ↦ h*prob I a j)) +
        (1-h) * (net I t c i * lateChance k (univ.erase i) (fun j ↦ h*prob I a j)
          (blend I h a c))) := by
  let f (b : ℕ) := if b = 0 then a else c
  have he : eligible I (twoDates h hh) f = blend I h a c := by
    funext i
    simp [eligible, rates, blend, f]
  rw [twoGate, scheduled_reward I _ _ k t, he]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp [twoDates_mean, reach, rates, prior, during, integral_vacancy, lateChance, blend]

end KUnitProphet
