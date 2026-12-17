module

public import KUnitProphet.Direct.Charge

/-!
# A static tag pays its own price

Exchange the labels only after freezing the full tape of tickets. The
charge keeps the independent calendar and uses the actual within-date ranks.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {n : ℕ}

/-- Probability of a particular late candidate having a long static suffix,
averaging over tie order only. -/
def exposure (B : ℕ → ℕ) (m : Fin n → Mark) (d : Fin n → ℕ) (i : Fin n) :=
  uniform fun r : Rank n ↦ bit (i ∈ danger B d m r)

/-- Upper bound on the fraction lost, averaged over ranks. -/
def cost (B : ℕ → ℕ) (k : ℕ) (m : Fin n → Mark) (d : Fin n → ℕ) :=
  ((k:ℝ) * ∑ i, exposure B m d i + ((candidates d m).card.descFactorial 2:ℝ)) *
    ((k:ℝ)^2)⁻¹

theorem mean_danger (B : ℕ → ℕ) (m : Fin n → Mark) (d : Fin n → ℕ) :
    (uniform fun σ : Rank n ↦ ((danger B d m σ.symm).card:ℝ)) =
      ∑ i, exposure B m d i := by
  unfold exposure
  rw [← uniform_sum, ← uniform_reindex (Equiv.inv (Rank n))
    (fun r ↦ ∑ i, bit (i ∈ danger B d m r))]
  simp only [sum_bit, filter_mem_eq_inter, univ_inter]
  rfl

/-- Equal static-tag loss after randomizing dates and relative ranks.
Only marks are fixed here, so the bound multiplies the full tagged prize. -/
theorem tag_loss (D : Law ℕ) (B : ℕ → ℕ) (m : Fin n → Mark) {k : ℕ} (hk : 0 < k)
    {i : Fin n} (hi : m i = .base) :
    (calendar D fun d l ↦ bit (i ∈ pick closedGuard d m l k) -
      bit (i ∈ pick (guard B) d m l k)) ≤ joint (fun _ ↦ D) (cost B k m) := by
  let F (j : Fin n) (d : Fin n → ℕ) (l : List (Fin n)) :=
    bit (j ∈ pick closedGuard d m l k) - bit (j ∈ pick (guard B) d m l k)
  have he (j : Fin n) (hj : j ∈ bases m) : calendar D (F j) = calendar D (F i) := by
    have e := (mem_bases.mp hj).trans hi.symm
    unfold F
    rw [calendar_sub, calendar_sub, calendar_exchange D closedGuard m k e,
      calendar_exchange D (guard B) m k e]
  have hm : (calendar D fun d l ↦ ∑ j ∈ bases m, F j d l) ≤
      (bases m).card * joint (fun _ ↦ D) (cost B k m) := by
    rw [calendar, ← joint_mul]
    refine joint_mono _ fun d _ ↦ ?_
    have h := uniform_le fun σ : Rank n ↦ loss_count B m k (ordered_date d σ) (byDate_order d σ)
    rw [uniform_mul, uniform_mul, uniform_add, uniform_mul, mean_danger, uniform_const] at h
    rw [cost, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact h
  rw [calendar_sum, sum_congr rfl he, sum_const, nsmul_eq_mul] at hm
  have hh : 0 < (bases m).card := card_pos.mpr ⟨i, mem_bases.mpr hi⟩
  exact le_of_mul_le_mul_left hm (by positivity)

/-- Actual expected filler payment on this tape, averaging over the tie order. -/
def earns (B : ℕ → ℕ) (k : ℕ) (i : Fin n) (w : Fin n → Trial) :=
  tagged .fill (w i) * chance (guard B) k i w

/-- Static offer price times the upper bound on its displaced share. -/
def loses (B : ℕ → ℕ) (k : ℕ) (i : Fin n) (w : Fin n → Trial) :=
  tagged .base (w i) * cost B k (flags w) (dates w)

private theorem tag_calendar (D : Law ℕ) (B : ℕ → ℕ)
    {k : ℕ} (hk : 0 < k) (w : Fin n → Ticket) (i : Fin n) (hx : 0 ≤ (w i).1) :
    (joint (fun _ : Fin n ↦ D) fun d ↦ earns B k i (fun j ↦ (w j, d j)) -
      loses B k i (fun j ↦ (w j, d j))) ≤
    calendar D fun d l ↦ (w i).1 * bit (i ∈ pick (guard B) d (fun j ↦ (w j).2) l k) -
      (w i).1 * bit (i ∈ pick closedGuard d (fun j ↦ (w j).2) l k) := by
  let m := fun j ↦ (w j).2
  let f (G : Guard) (d : Fin n → ℕ) (l : List (Fin n)) := bit (i ∈ pick G d m l k)
  rw [joint_sub, calendar_sub, calendar_mul, calendar_mul]
  change (joint (fun _ ↦ D) fun d ↦ (w i).1 * bit (m i = .fill) *
    uniform fun σ : Rank n ↦ f (guard B) d (byDate d (List.ofFn σ))) -
    (joint (fun _ ↦ D) fun d ↦ (w i).1 * bit (m i = .base) * cost B k m d) ≤
    (w i).1 * calendar D (f (guard B)) - (w i).1 * calendar D (f closedGuard)
  rw [joint_mul, joint_mul]
  change (w i).1 * bit (m i = .fill) * calendar D (f (guard B)) - _ ≤ _
  by_cases hm : m i = .base
  · have he := tag_loss D B m hk hm
    rw [calendar_sub] at he
    rw [bit_true hm, bit_false (by simp [hm] : ¬ m i = .fill), mul_zero, zero_mul, mul_one]
    unfold f
    linarith only [mul_le_mul_of_nonneg_left he hx]
  · have he : calendar D (f closedGuard) = 0 := by
      have hn (d : Fin n → ℕ) (l) : i ∉ pick closedGuard d m l k :=
        fun h ↦ hm (mem_bases.mp (closed_base h))
      simp [calendar, f, hn, joint_const, bit]
    have hp : 0 ≤ calendar D (f (guard B)) := by
      rw [← joint_const (fun _ : Fin n ↦ D) 0]
      refine joint_mono _ fun d _ ↦ ?_
      exact (uniform_const (α := Rank n) 0).symm.le.trans (uniform_le fun _ ↦ bit_nn _)
    rw [he, bit_false hm, mul_zero, zero_mul, sub_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hx (bit_le_one _)) hp

private theorem sum_picked (G : Guard) (d : Fin n → ℕ) (w : Fin n → Ticket)
    (l : List (Fin n)) (k : ℕ) :
    (∑ i, (w i).1 * bit (i ∈ pick G d (fun j ↦ (w j).2) l k)) = pickedPay G d w l k := by
  simp only [bit, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, pickedPay]

variable {I : Instance n} {k : ℕ} {A : Anchor I k} (P : A.Pool)

/-- Compare the guarded policy's actual reward with the static anchor,
using the static label's own value in the upper bound on its loss. -/
theorem ledger (D : Law ℕ) (B : ℕ → ℕ) :
    ∑ i, (joint (P.trials D) (earns B k i) - joint (P.trials D) (loses B k i)) ≤
    (P.guarded D (guard B)).reward I k - A.gate.reward I k := by
  rw [← P.closed_reward D, P.mark_reward, P.mark_reward, ← joint_sub]
  let F (w : Fin n → Ticket) (d : Fin n → ℕ) :=
    ∑ i, (earns B k i (fun j ↦ (w j, d j)) - loses B k i (fun j ↦ (w j, d j)))
  have he : (∑ i, (joint (P.trials D) (earns B k i) - joint (P.trials D) (loses B k i))) =
      joint P.draw (fun w ↦ joint (fun _ ↦ D) (F w)) := by
    rw [joint_pair]
    simp only [F, joint_sum, joint_sub]
    rfl
  rw [he]
  refine joint_mono _ fun w hw ↦ ?_
  have h := sum_le_sum (s := univ) fun i _ ↦
    tag_calendar D B A.pos w i (P.draw_nn (hw i))
  rw [← joint_sum, ← calendar_sum] at h
  simp only [sum_sub_distrib, sum_picked, calendar_sub] at h
  unfold F
  simp only [sum_sub_distrib]
  exact h

end KUnitProphet.Direct
