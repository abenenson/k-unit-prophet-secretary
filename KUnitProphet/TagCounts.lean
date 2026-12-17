module

public import KUnitProphet.ReserveClock

/-!
# Removing focal labels before counting

Refresh a marked trial independently, then evaluate each rival count
by its Bernoulli parameters. This does not require the tagged event
to have positive probability.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

theorem joint_condition {α : Type} (L : Fin n → Law α) (i : Fin n) (f : (Fin n → α) → ℝ) :
    joint L f = (L i).mean (fun u ↦ joint L fun w ↦ f (Function.update w i u)) := by
  rw [joint_refresh L i f, joint_mean]

/-- Number of labels with the specified mark and date condition. -/
def hits (a : Mark) (Q : ℕ → Prop) [DecidablePred Q] (S : Finset (Fin n)) (w : Fin n → Trial) :=
  (S.filter fun j ↦ (w j).1.2 = a ∧ Q (w j).2).card

theorem hits_update (a : Mark) (Q : ℕ → Prop) [DecidablePred Q]
    {S : Finset (Fin n)} (w : Fin n → Trial) {i : Fin n} (hi : i ∈ S) (u : Trial) :
    hits a Q S (Function.update w i u) =
      hits a Q (S.erase i) w + if u.1.2 = a ∧ Q u.2 then 1 else 0 := by
  unfold hits
  have he : ((S.erase i).filter fun j ↦ (Function.update w i u j).1.2 = a ∧
      Q (Function.update w i u j).2) = ((S.erase i).filter fun j ↦ (w j).1.2 = a ∧ Q (w j).2) :=
    filter_congr fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
  conv_lhs => arg 1; arg 2; rw [← insert_erase hi]
  rw [filter_insert, he, Function.update_self]
  split
  · exact card_insert_of_notMem (by simp)
  · rfl

theorem hits_base (w : Fin n → Trial) :
    (bases (flags w)).card = hits .base (fun _ ↦ True) univ w := by
  simp [hits, bases, flags]
  rfl

theorem hits_candidates (w : Fin n → Trial) :
    (candidates (dates w) (flags w)).card = hits .fill (0 < ·) univ w := rfl

theorem hits_suffix (w : Fin n → Trial) (b : ℕ) :
    (suffix (dates w) (flags w) b).card = hits .base (b ≤ ·) univ w := rfl

theorem hits_future (w : Fin n → Trial) (b : ℕ) :
    (future (dates w) (flags w) b).card = hits .base (b < ·) univ w := rfl

namespace Reserve

variable {k : ℕ} {I : Instance n} (R : Reserve I k)

theorem trial_nn {i : Fin n} {u : Trial} (hu : u ∈ (R.laws i).support) : 0 ≤ u.1.1 :=
  R.P.draw_nn (mem_product.mp hu).1

theorem trial_test (i : Fin n) (a : Mark) (Q : ℕ → Prop) [DecidablePred Q] :
    (R.laws i).mean (fun u ↦ bit (u.1.2 = a ∧ Q u.2)) =
    (clock k).mean (fun b ↦ bit (Q b)) * (R.P.draw i).mean (fun v ↦ bit (v.2 = a)) := by
  rw [laws, Anchor.Pool.trials, Law.mean_pair, ← Law.mean_mul]
  apply Law.mean_congr
  intro v _
  by_cases h : v.2 = a
  · simp [bit, h]
  · simp [bit, h]

/-- Distribution of a count on any subset. In applications the subset excludes
either a single focal tag or both tags of a possible displacement. -/
theorem joint_hits (a : Mark) (Q : ℕ → Prop) [DecidablePred Q] (S : Finset (Fin n))
    (f : ℕ → ℝ) :
    (joint R.laws fun w ↦ f (hits a Q S w)) =
      countMean S (fun i ↦ (clock k).mean (fun b ↦ bit (Q b)) *
        (R.P.draw i).mean (fun v ↦ bit (v.2 = a))) f := by
  simp_rw [← R.trial_test _ a Q]
  rw [← joint_count R.laws S (fun _ u ↦ bit (u.1.2 = a ∧ Q u.2)) f]
  refine joint_congr _ fun w _ ↦ ?_
  unfold bit
  rw [countMean_filter S (fun j ↦ (w j).1.2 = a ∧ Q (w j).2) (fun _ ↦ 1), countMean_one]
  rfl

theorem mean_tagged (i : Fin n) :
    (R.laws i).mean (tagged .base) = net I 0 (cut R.A.t R.A.r) i := by
  rw [laws, Anchor.Pool.trials, Law.mean_pair, ← R.P.mean_base_price]
  simp only [tagged]
  exact Law.mean_congr _ fun v _ ↦ (clock k).mean_const (v.1 * bit (v.2 = .base))

theorem candidate_price (i : Fin n) :
    (R.laws i).mean (fun u ↦ u.1.1 * bit (u.1.2 = .fill ∧ 0 < u.2)) =
    δ * net I 0 R.P.extra i := by
  rw [laws, Anchor.Pool.trials, Law.mean_pair, ← R.P.mean_fill_price, ← Law.mean_mul]
  apply Law.mean_congr
  intro v _
  dsimp only
  rw [Law.mean_mul]
  by_cases h : v.2 = .fill
  · simp [h, clock_late, mul_comm]
  · simp [h, bit]

end Reserve
end KUnitProphet
