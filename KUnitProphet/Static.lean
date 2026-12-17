module

public import KUnitProphet.Anchor

/-!
# The static gate and the prophet benchmark

The prophet is bounded by k times the cutoff plus the full expected
premium. The calibrated gate obtains the same fraction of both terms.
This formalizes the finite-support case of the static guarantee of N. Arnosti and W. Ma,
*Tight Guarantees for Static Threshold Policies in the Prophet Secretary Problem*,
[Operations Research 71 (2023)](https://doi.org/10.1287/opre.2022.2419),
[Theorem 2 and Remark 1](https://arxiv.org/pdf/2108.12893#page=5).
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Expected positive excess of a single price over t. -/
def premium (I : Instance n) (t : ℝ) (i : Fin n) :=
  (I i).toLaw.mean fun x ↦ max (x-t) 0

/-- The threshold upper bound on the offline benchmark. -/
def envelope (I : Instance n) (k : ℕ) (t : ℝ) := k*t + ∑ i, premium I t i

theorem premium_nn (I : Instance n) (t : ℝ) (i : Fin n) : 0 ≤ premium I t i :=
  (I i).toLaw.mean_nn fun _ _ ↦ le_max_right _ _

theorem net_cut (I : Instance n) (t : ℝ) (r : Coin) (i : Fin n) :
    net I t (cut t r) i = premium I t i := by
  apply Law.mean_congr
  intro x _
  rcases lt_trichotomy x t with h | rfl | h
  · rw [cut_below _ h, max_eq_right (sub_nonpos.mpr h.le)]
    exact mul_zero _
  · simp
  · rw [cut_above _ h, max_eq_left (sub_nonneg.mpr h.le)]
    exact mul_one _

theorem prophet_nn (I : Instance n) (k : ℕ) : 0 ≤ prophet I k := by
  refine (joint_const (fun i ↦ (I i).toLaw) 0).symm.le.trans (joint_mono _ ?_)
  intro x _
  simpa using sum_le_topK x (S := ∅) (k := k) (by simp)

theorem topK_le (x : Fin n → ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    topK k x ≤ k*t + ∑ i, max (x i - t) 0 := by
  apply sup'_le
  intro S _
  split
  next h =>
    calc
      _ ≤ ∑ i ∈ S, (t + max (x i - t) 0) :=
        sum_le_sum fun i _ ↦ by linarith [le_max_left (x i - t) 0]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht)
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ le_max_right _ _)
  next => exact add_nonneg (mul_nonneg (by positivity) ht) (sum_nonneg fun _ _ ↦ le_max_right _ _)

/-- The offline player can collect at most the floor on k labels plus all premiums. -/
theorem prophet_le_envelope (I : Instance n) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    prophet I k ≤ envelope I k t := by
  refine (joint_mono (fun i ↦ (I i).toLaw) fun x _ ↦ topK_le x k ht).trans_eq ?_
  rw [joint_add, joint_const, joint_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ ↦ joint_coord _ i (fun x ↦ max (x-t) 0))

/-- The single date used by a static rule. -/
def singleDate : Law ℕ where
  support := {0}
  mass := fun _ ↦ 1
  nonneg := fun _ _ ↦ zero_le_one
  total := by simp

@[simp] theorem singleDate_mean (f : ℕ → ℝ) : singleDate.mean f = f 0 := by
  simp [singleDate, Law.mean]

/-- A fixed test throughout the game. -/
def static (a : ℝ → Coin) := scheduled singleDate (fun _ ↦ a)

@[simp] theorem static_card (a : ℝ → Coin) : (static a).dates.support.card = 1 :=
  card_singleton _

theorem static_reward (I : Instance n) (k : ℕ) (t : ℝ) (a : ℝ → Coin) :
    (static a).reward I k = t * capped k univ (prob I a) +
      ∑ i, net I t a i * acceptance k (univ.erase i) (prob I a) := by
  rw [static, scheduled_reward I _ _ _ t]
  have he : eligible I singleDate (fun _ ↦ a) = prob I a := by
    funext i
    exact singleDate_mean _
  simp only [he, singleDate_mean, reach, prior, during, rates, lt_self_iff_false,
    ↓reduceIte, zero_add, integral_vacancy]

theorem static_all (I : Instance n) {k : ℕ} (hk : n ≤ k) :
    (static (fun _ ↦ 1)).reward I k = prophet I k := by
  have he (d : Fin n → ℕ) : (static (fun _ ↦ 1)).policy d = takeAll n := by
    funext h r i x
    exact Subtype.ext rfl
  simp only [Gate.reward, he, joint_const, takeAll_reward I k hk]

namespace Anchor

variable {I : Instance n} {k : ℕ} (A : Anchor I k)

/-- Static cutoff with the calibrated tie probability. -/
def gate := static (cut A.t A.r)

/-- Retain the full leave-one-out benefit on the premium. -/
theorem payoff : A.gate.reward I k = A.t * (k * gamma k) +
    ∑ i, premium I A.t i * acceptance k (univ.erase i) A.p := by
  rw [gate, static_reward I _ A.t, A.cap]
  simp only [net_cut, p]

theorem lower : gamma k * envelope I k A.t ≤ A.gate.reward I k := by
  rw [A.payoff, envelope, mul_add, mul_sum, show gamma k * (k * A.t) = A.t * (k * gamma k) by ring]
  refine add_le_add le_rfl (sum_le_sum fun i _ ↦ ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (A.rank_erase i) (premium_nn ..)

end Anchor

/-- For independent nonnegative finite-support laws and positive capacity,
one price cutoff with a common tie coin attains the correlation-gap guarantee.
When n ≤ k the witness is `cut 0 1`, which accepts every supported price. -/
theorem static_cutoff (I : Instance n) (k : ℕ) (hk : 0 < k) :
    ∃ t : ℝ, ∃ r : Coin, gamma k * prophet I k ≤ (static (cut t r)).reward I k := by
  rcases le_total n k with hn | hn
  · refine ⟨0, 1, ?_⟩
    have he : (static (cut 0 1)).reward I k = (static (fun _ ↦ 1)).reward I k := by
      have hp : prob I (fun _ ↦ 1) = fun _ ↦ 1 := by funext i; simp [prob]
      have hv : net I 0 (cut 0 1) = net I 0 (fun _ ↦ 1) := by
        funext i
        refine Law.mean_congr _ fun v hv ↦ ?_
        rw [cut_one, ite_eq_left ((I i).value_nonneg _ hv)]
      rw [static_reward I k 0, static_reward I k 0 (fun _ ↦ 1), prob_all, hp, hv]
    rw [he, static_all I hn]
    exact mul_le_of_le_one_left (prophet_nn ..) (gamma_lt_one hk).le
  obtain ⟨A⟩ := anchor_exists I hk hn
  exact ⟨A.t, A.r, (mul_le_mul_of_nonneg_left (prophet_le_envelope I k A.nonneg)
    (gamma_pos hk).le).trans A.lower⟩

/-- For independent nonnegative finite-support laws, one static gate achieves
the correlation-gap guarantee at every positive capacity. -/
theorem static_gate (I : Instance n) (k : ℕ) (hk : 0 < k) :
    ∃ a : ℝ → Coin, gamma k * prophet I k ≤ (static a).reward I k := by
  obtain ⟨t, r, h⟩ := static_cutoff I k hk
  exact ⟨cut t r, h⟩

/-- For independent nonnegative finite-support laws and positive capacity,
the optimal online reward is at least γₖ times the expected top-k sum. -/
theorem static_bound (I : Instance n) (k : ℕ) (hk : 0 < k) :
    gamma k * prophet I k ≤ online I k := by
  obtain ⟨a, ha⟩ := static_gate I k hk
  exact ha.trans (Gate.reward_le_online I k (static a))

end KUnitProphet
