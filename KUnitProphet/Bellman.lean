module

public import KUnitProphet.Product

/-!
# Capacity and the two continuations

The policy and Bellman recursions use the same marginal expectations.
The threshold rule attains the larger continuation for every offer.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

namespace Bellman

/-- The unseen labels after a history of observations and decisions. -/
def remaining : History n → Finset (Fin n)
  | [] => univ
  | (i, _, _) :: h => (remaining h).erase i

/-- The expected return from using a private coin to choose between two actions. -/
def mix (p : Coin) (a b : ℝ) := p.val * a + (1-p.val) * b

theorem mix_nonneg (p : Coin) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mix p a b :=
  add_nonneg (mul_nonneg p.property.1 ha) (mul_nonneg (sub_nonneg.mpr p.property.2) hb)

theorem mix_le (p : Coin) {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    mix p a b ≤ max c d := by
  have h := mul_le_mul_of_nonneg_left (ha.trans (le_max_left c d)) p.property.1
  have g := mul_le_mul_of_nonneg_left (hb.trans (le_max_right c d)) (sub_nonneg.mpr p.property.2)
  unfold mix
  linarith only [h, g]

variable (E : Fin n → (ℝ → ℝ) → ℝ)

/-- Expected policy payoff with m arrivals left, unseen set S and r slots.
The new observation and the decision are both retained in the history. -/
def eval (π : Policy n) : ℕ → Finset (Fin n) → ℕ → History n → ℝ
  | 0, _, _, _ => 0
  | _ + 1, _, 0, _ => 0
  | m + 1, S, r + 1, h =>
    (∑ i ∈ S, E i fun v ↦ mix (π h (r+1) i v)
      (v + eval π m (S.erase i) r ((i, v, true) :: h))
      (eval π m (S.erase i) (r+1) ((i, v, false) :: h))) / S.card

/-- Bellman value with m arrivals left, unseen set S and r slots. Taking
the current offer earns its value and leaves one fewer slot. -/
def value : ℕ → Finset (Fin n) → ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | m + 1, S, r + 1 =>
    (∑ i ∈ S, E i fun v ↦ max (v + value m (S.erase i) r)
      (value m (S.erase i) (r+1))) / S.card

/-- Accept exactly when the current value covers the opportunity cost of a slot. -/
def optimal : Policy n := fun h r i v ↦
  let S := (remaining h).erase i
  if value E S.card S r ≤ v + value E S.card S (r-1) then 1 else 0

/-- Threshold decisions attain the Bellman value at every consistent history. -/
theorem optimal_eval (m r : ℕ) (h : History n) (hc : (remaining h).card = m) :
    eval E (optimal E) m (remaining h) r h = value E m (remaining h) r := by
  induction m generalizing h r with
  | zero => rfl
  | succ m ih =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [eval, value]
      congr 1
      refine sum_congr rfl fun i hi ↦ congrArg (E i) (funext fun v ↦ ?_)
      have hs : ((remaining h).erase i).card = m := by rw [card_erase_of_mem hi, hc]; rfl
      have ha := ih r ((i, v, true) :: h) hs
      have hb := ih (r+1) ((i, v, false) :: h) hs
      rw [remaining] at ha hb
      simp only [ha, hb, optimal, hs, Nat.add_sub_cancel]
      split
      · next hle => simp [mix, max_eq_left hle]
      · next hlt => simp [mix, max_eq_right (le_of_not_ge hlt)]

end Bellman

/-- Marginal expectations of the given finite-support laws. -/
def means (I : Instance n) (i : Fin n) := (I i).toLaw.mean

/-- The finite-subset Bellman recursion for a finite-support instance. -/
def bellman (I : Instance n) := Bellman.value (means I)

theorem eval_le_bellman (I : Instance n) (π : Policy n) (m : ℕ)
    (S : Finset (Fin n)) (r : ℕ) (h : History n) :
    Bellman.eval (means I) π m S r h ≤ bellman I m S r := by
  unfold bellman
  induction m generalizing S r h with
  | zero => exact le_rfl
  | succ m ih =>
    cases r with
    | zero => exact le_rfl
    | succ r =>
      rw [Bellman.eval, Bellman.value]
      refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
      exact Law.mean_mono _ fun _ _ ↦ Bellman.mix_le _ (add_le_add le_rfl (ih _ _ _)) (ih _ _ _)

end KUnitProphet
