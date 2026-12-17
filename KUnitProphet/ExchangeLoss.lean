module

public import KUnitProphet.Calendar

/-!
# From displaced counts to a tagged probability

The fixed mark vector determines all static names. Average the loss
over this set by exchangeability, then apply the pathwise bound.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

theorem sum_bit (S : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
    (∑ i ∈ S, bit (P i)) = (S.filter P).card := by
  simp [bit]

/-- Loss bound for a static tag on a marked, dated tape. -/
def charge (B : ℕ → ℝ) (k : ℕ) (m : Fin n → Mark) (d : Fin n → ℕ) :=
  2 / (k:ℝ) * (risky B d m).card + bit (k ≤ 2*(candidates d m).card)

private theorem loss_count (B : ℕ → ℝ) (m : Fin n → Mark) {k : ℕ} (hk : 0 < k)
    (d : Fin n → ℕ) (l : List (Fin n)) (hl : Ordered d l) :
    (∑ i ∈ bases m, (bit (i ∈ pick closedGuard d m l k) -
      bit (i ∈ pick (protect B) d m l k))) ≤ (bases m).card * charge B k m d := by
  have hp : (0 : ℝ) < k := by positivity
  have hn : 0 ≤ 2 / (k:ℝ) * (risky B d m).card := by positivity
  unfold charge
  rcases lt_or_ge (2*(bases m).card) k with hs | hs
  · have h (i) (hi : i ∈ bases m) :
        bit (i ∈ pick closedGuard d m l k) - bit (i ∈ pick (protect B) d m l k)
          ≤ 2/(k:ℝ) * (risky B d m).card + bit (k ≤ 2*(candidates d m).card) := by
      by_cases hm : i ∈ pick (protect B) d m l k
      · rw [bit_true hm]
        exact (sub_nonpos.mpr (bit_le_one _)).trans (add_nonneg hn (bit_nn _))
      · rw [bit_false hm, sub_zero, bit_true (rare_displacement B hl hi hs hm)]
        exact (bit_le_one _).trans (le_add_of_nonneg_left hn)
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h
  · have hc : pick closedGuard d m l k ⊆ bases m := fun _ h ↦ closed_base h
    have ha : (2:ℝ)*(bases m).card ≥ k := by exact_mod_cast hs
    have hu : (1:ℝ) ≤ (bases m).card * (2/k) := by
      rw [← mul_div_assoc, le_div_iff₀ hp]
      linarith
    have he : ((pick closedGuard d m l k).card:ℝ) ≤
        (pick (protect B) d m l k ∩ bases m).card + ((risky B d m).card:ℝ) := by
      exact_mod_cast displacement B m hl k
    rw [sum_sub_distrib, sum_bit, sum_bit, filter_mem_eq_inter, filter_mem_eq_inter,
      inter_eq_right.mpr hc, inter_comm, mul_add, ← mul_assoc]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (bit_nn _))
    exact (sub_le_iff_le_add'.mpr he).trans (le_mul_of_one_le_left (by positivity) hu)

/-- All static labels lose the same probability after averaging the independent
bucket assignments and order. The bound conditions on marks but is independent
of prices, so it may subsequently be multiplied by the actual tagged price. -/
theorem exchange_loss (D : Law ℕ) (B : ℕ → ℝ) (m : Fin n → Mark) {k : ℕ} (hk : 0 < k)
    {i : Fin n} (hi : m i = .base) :
    (calendar D fun d l ↦ bit (i ∈ pick closedGuard d m l k) -
      bit (i ∈ pick (protect B) d m l k)) ≤ joint (fun _ ↦ D) (charge B k m) := by
  let F (j : Fin n) (d : Fin n → ℕ) (l : List (Fin n)) :=
    bit (j ∈ pick closedGuard d m l k) - bit (j ∈ pick (protect B) d m l k)
  have he (j : Fin n) (hj : j ∈ bases m) : calendar D (F j) = calendar D (F i) := by
    have e := (mem_bases.mp hj).trans hi.symm
    unfold F
    rw [calendar_sub, calendar_sub, calendar_exchange D closedGuard m k e,
      calendar_exchange D (protect B) m k e]
  have hm := calendar_mono D (fun d l ↦ ∑ j ∈ bases m, F j d l)
    (fun d _ ↦ (bases m).card * charge B k m d) (loss_count B m hk)
  rw [calendar_sum, sum_congr rfl he, sum_const, nsmul_eq_mul,
    calendar_mul, calendar_dates] at hm
  have hh : 0 < (bases m).card := card_pos.mpr ⟨i, mem_bases.mpr hi⟩
  exact le_of_mul_le_mul_left hm (by positivity)

end KUnitProphet
