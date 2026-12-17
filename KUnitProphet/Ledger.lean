module

public import KUnitProphet.ExchangeLoss

/-!
# Price-weighted accounting for the reserve

The actual tagged price multiplies the displacement bound after the
calendar average. Each filler gain has a separate sufficient condition
on dates and potential marks.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Sufficient condition, given an optional mark, for a tagged sale. -/
def enough (B : ℕ → ℝ) (k : ℕ) (m : Fin n → Mark) (d : Fin n → ℕ) (i : Fin n) :=
  bit (0 < d i ∧ B (d i) + (bases m).card + (candidates d m).card <
      (k:ℝ) + (future d m (d i)).card)

private theorem tag_calendar (D : Law ℕ) (B : ℕ → ℝ) (hB : ∀ b, 0 ≤ B b)
    {k : ℕ} (hk : 0 < k) (m : Fin n → Mark) (i : Fin n) (x : ℝ) (hx : 0 ≤ x) :
    (joint (fun _ : Fin n ↦ D) fun d ↦ x * bit (m i = .fill) * enough B k m d i -
      x * bit (m i = .base) * charge B k m d) ≤
    calendar D fun d l ↦ x * bit (i ∈ pick (protect B) d m l k) -
      x * bit (i ∈ pick closedGuard d m l k) := by
  cases hm : m i with
  | base =>
    have he := exchange_loss D B m hk hm
    simp only [calendar_sub] at he
    simp only [bit, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, mul_one,
      joint_sub, joint_const, joint_mul, calendar_sub, calendar_mul]
    unfold bit at he
    linarith only [mul_le_mul_of_nonneg_left he hx]
  | fill =>
    rw [← calendar_dates]
    refine calendar_mono _ _ _ fun d l hl ↦ ?_
    have hn : i ∉ pick closedGuard d m l k := by
      intro h
      have he := mem_bases.mp (closed_base h)
      rw [hm] at he
      contradiction
    rw [bit_false hn, bit_true rfl, bit_false (by decide : ¬ Mark.fill = .base)]
    simp only [mul_zero, zero_mul, sub_zero, mul_one]
    refine mul_le_mul_of_nonneg_left (bit_le ?_) hx
    intro h
    exact picked_of_slack hl (mem_candidates.mpr ⟨hm, h.1⟩) (hB _) h.2
  | skip =>
    rw [← calendar_dates]
    refine calendar_mono _ _ _ fun d l _ ↦ ?_
    have hn : i ∉ pick closedGuard d m l k := by
      intro h
      have he := mem_bases.mp (closed_base h)
      rw [hm] at he
      contradiction
    rw [bit_false hn, bit_false (by decide : ¬ Mark.skip = .fill),
      bit_false (by decide : ¬ Mark.skip = .base)]
    simp only [mul_zero, zero_mul, sub_zero]
    exact mul_nonneg hx (bit_nn _)

private theorem sum_picked (G : Guard) (d : Fin n → ℕ) (w : Fin n → Ticket)
    (l : List (Fin n)) (k : ℕ) :
    (∑ i, (w i).1 * bit (i ∈ pick G d (fun j ↦ (w j).2) l k)) = pickedPay G d w l k := by
  simp only [bit, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, pickedPay]

/-- A ticket paired with its independent date. -/
abbrev Trial := Ticket × ℕ

/-- The marks on a dated tape. -/
def flags (w : Fin n → Trial) (i : Fin n) := (w i).1.2

/-- The buckets on a dated tape. -/
def dates (w : Fin n → Trial) (i : Fin n) := (w i).2

/-- Monetary weight of a tag with the specified mark. -/
def tagged (a : Mark) (u : Trial) := u.1.1 * bit (u.1.2 = a)

/-- Guaranteed gain from an optional tag. -/
def earns (B : ℕ → ℝ) (k : ℕ) (i : Fin n) (w : Fin n → Trial) :=
  tagged .fill (w i) * enough B k (flags w) (dates w) i

/-- Upper charge for the displacement of a static tag. -/
def loses (B : ℕ → ℝ) (k : ℕ) (i : Fin n) (w : Fin n → Trial) :=
  tagged .base (w i) * charge B k (flags w) (dates w)

namespace Anchor.Pool

variable {I : Instance n} {k : ℕ} {A : Anchor I k} (P : Pool A)

/-- Independent law of a price, mark and date at each label. -/
def trials (D : Law ℕ) (i : Fin n) := (P.draw i).pair D

/-- Pricing the static losses by exchangeability and the filler gains by a
sufficient condition gives a lower bound on the change in actual gate reward. -/
theorem ledger (D : Law ℕ) (B : ℕ → ℝ) (hB : ∀ b, 0 ≤ B b) :
    ∑ i, (joint (P.trials D) (earns B k i) - joint (P.trials D) (loses B k i)) ≤
    (P.guarded D (protect B)).reward I k - A.gate.reward I k := by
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
    tag_calendar D B hB A.pos (fun j ↦ (w j).2) i (w i).1 (P.draw_nn (hw i))
  rw [← joint_sum, ← calendar_sum] at h
  simp only [sum_sub_distrib, sum_picked, calendar_sub] at h
  unfold F
  simp only [sum_sub_distrib]
  exact h

end Anchor.Pool
end KUnitProphet
