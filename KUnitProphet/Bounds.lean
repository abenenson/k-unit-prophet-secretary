module

public import KUnitProphet.Model
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Bounds on the online value

Every feasible play is dominated by the best offline subset. A policy accepting
every arrival attains the prophet benchmark when all labels fit.
-/

public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Pointwise comparison on the support suffices for the product expectation. -/
theorem joint_mono {α : Type} (L : Fin n → Law α) {f g : (Fin n → α) → ℝ}
    (h : ∀ x, (∀ i, x i ∈ (L i).support) → f x ≤ g x) : joint L f ≤ joint L g := by
  apply sum_le_sum
  intro x hx
  have hu := Fintype.mem_piFinset.mp hx
  exact mul_le_mul_of_nonneg_left (h x hu) (prod_nonneg fun i _ ↦ (L i).nonneg _ (hu i))

/-- Constant payoffs are unchanged by the product expectation. -/
theorem joint_const {α : Type} (L : Fin n → Law α) (c : ℝ) :
    joint L (fun _ ↦ c) = c := by
  unfold joint
  rw [← sum_mul, ← prod_univ_sum (fun i ↦ (L i).support) (fun i ↦ (L i).mass)]
  simp [Law.total]

/-- Every set that fits in the available slots is feasible for the prophet. -/
theorem sum_le_topK (x : Fin n → ℝ) {S : Finset (Fin n)} {k : ℕ} (h : S.card ≤ k) :
    ∑ i ∈ S, x i ≤ topK k x := by
  unfold topK
  apply le_sup'_of_le _ (mem_powerset.mpr (subset_univ S))
  simp [h]

private theorem play_bound (π : Policy n) (x : Fin n → ℝ) (k : ℕ)
    (l : List (Fin n)) (r : ℕ) (h : History n) (T : Finset (Fin n))
    (hl : l.Nodup) (ht : ∀ i ∈ l, i ∉ T) (hc : T.card + r ≤ k) :
    ∑ i ∈ T, x i + play π x l r h ≤ topK k x := by
  induction l generalizing r h T with
  | nil =>
    rw [play, add_zero]
    exact sum_le_topK x ((Nat.le_add_right _ _).trans hc)
  | cons i l ih =>
    cases r with
    | zero =>
      rw [play, add_zero]
      exact sum_le_topK x hc
    | succ r =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      have hn := ht i List.mem_cons_self
      have hs := ih (r+1) ((i, x i, false) :: h) T hl
        (fun j hj ↦ ht j (List.mem_cons_of_mem i hj)) hc
      have ha := ih r ((i, x i, true) :: h) (insert i T) hl (by
        intro j hj
        rw [mem_insert]
        exact not_or.mpr ⟨fun he ↦ hi (he ▸ hj), ht j (List.mem_cons_of_mem i hj)⟩)
        (by rw [card_insert_of_notMem hn, Nat.add_right_comm]; exact hc)
      rw [sum_insert hn] at ha
      have hp := (π h (r+1) i (x i)).property
      rw [play]
      linarith only [mul_le_mul_of_nonneg_left ha hp.1,
        mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hp.2)]

/-- Even a policy with full recall cannot exceed the expected offline top-k sum. -/
theorem reward_le_prophet (I : Instance n) (k : ℕ) (π : Policy n) :
    reward I k π ≤ prophet I k := by
  apply joint_mono
  intro x _
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), topK k x := by
      apply sum_le_sum
      intro σ _
      simpa using play_bound π x k (List.ofFn σ) k [] ∅
        (List.nodup_ofFn.mpr σ.injective) (by simp) (by simp)
    _ = _ := by simp [mul_comm]

/-- The range defining the online value is bounded by the prophet. -/
theorem reward_le_online (I : Instance n) (k : ℕ) (π : Policy n) :
    reward I k π ≤ online I k := by
  refine le_csSup ⟨prophet I k, ?_⟩ ⟨π, rfl⟩
  rintro _ ⟨ρ, rfl⟩
  exact reward_le_prophet I k ρ

/-- Accept every arrival for which a slot remains. -/
@[expose] def takeAll (n : ℕ) : Policy n := fun _ _ _ _ ↦ ⟨1, zero_le_one, le_rfl⟩

/-- In the finite-support game the optimal online value is at most the prophet benchmark. -/
theorem online_le_prophet (I : Instance n) (k : ℕ) : online I k ≤ prophet I k := by
  refine csSup_le ⟨_, takeAll n, rfl⟩ ?_
  rintro _ ⟨π, rfl⟩
  exact reward_le_prophet I k π

/-- A gate's private date sample gives a mixture of feasible policies. -/
theorem Gate.reward_le_online (I : Instance n) (k : ℕ) (g : Gate) :
    g.reward I k ≤ online I k := by
  exact (joint_mono (fun _ : Fin n ↦ g.dates) (g := fun _ ↦ online I k)
    (fun t _ ↦ KUnitProphet.reward_le_online I k (g.policy t))).trans_eq (joint_const _ _)

private theorem takeAll_play (x : Fin n → ℝ) (l : List (Fin n)) (k : ℕ)
    (h : History n) (hl : l.Nodup) (hk : l.length ≤ k) :
    play (takeAll n) x l k h = ∑ i ∈ l.toFinset, x i := by
  induction l generalizing k h with
  | nil => simp [play]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    cases k with
    | zero => simp at hk
    | succ k =>
      have hlt : l.length ≤ k := Nat.le_of_succ_le_succ hk
      rw [play, List.toFinset_cons, sum_insert (by simpa using hi)]
      simp only [ih k _ hl hlt, takeAll, one_mul, sub_self, zero_mul, add_zero]

/-- If capacity covers the finite-support instance, the take-all policy is exact. -/
theorem takeAll_reward (I : Instance n) (k : ℕ) (hk : n ≤ k) :
    reward I k (takeAll n) = prophet I k := by
  refine le_antisymm (reward_le_prophet I k _) ?_
  apply joint_mono
  intro x hx
  have hsum : topK k x ≤ ∑ i, x i := by
    apply sup'_le
    intro S _
    split
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun i _ _ ↦ (I i).value_nonneg _ (hx i))
    · exact sum_nonneg fun i _ ↦ (I i).value_nonneg _ (hx i)
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  refine hsum.trans ((le_div_iff₀ hp).mpr ?_)
  calc
    _ = ∑ _σ : Equiv.Perm (Fin n), ∑ i, x i := by simp [mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro σ _
      have hu : (List.ofFn σ).toFinset = univ := by
        ext i
        simp [List.mem_ofFn, σ.surjective i]
      rw [takeAll_play _ _ _ _ (List.nodup_ofFn.mpr σ.injective) (by simpa using hk), hu]

/-- For finite-support laws, if there are at least as many slots as offers,
taking everything achieves the prophet benchmark. -/
theorem online_of_capacity (I : Instance n) (k : ℕ) (hk : n ≤ k) :
    online I k = prophet I k := by
  exact le_antisymm (online_le_prophet I k)
    ((takeAll_reward I k hk).symm.le.trans (reward_le_online I k _))

end KUnitProphet
