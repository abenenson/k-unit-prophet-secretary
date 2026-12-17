module

public import KUnitProphet.Reach

/-!
# An exact payoff decomposition for scheduled gates

Subtract a common floor from every selected value. The number selected
has the capped count law, and each net value is weighted by its reach.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Eligibility probability at label i for a given coin function. -/
def prob (I : Instance n) (a : ℝ → Coin) (i : Fin n) := (I i).toLaw.mean fun x ↦ a x

/-- Mean eligible surplus above a floor t. -/
def net (I : Instance n) (t : ℝ) (a : ℝ → Coin) (i : Fin n) :=
  (I i).toLaw.mean fun x ↦ (x - t) * a x

/-- Eligibility probability conditional on one date bucket. -/
def rates (I : Instance n) (a : ℕ → ℝ → Coin) (i : Fin n) (b : ℕ) := prob I (a b) i

/-- Total probability that label i qualifies across all date buckets. -/
def eligible (I : Instance n) (D : Law ℕ) (a : ℕ → ℝ → Coin) (i : Fin n) :=
  D.mean (rates I a i)

theorem prob_mem (I : Instance n) (a : ℝ → Coin) (i : Fin n) :
    prob I a i ∈ Set.Icc (0 : ℝ) 1 := (I i).toLaw.mean_mem fun x _ ↦ (a x).property

theorem eligible_mem (I : Instance n) (D : Law ℕ) (a : ℕ → ℝ → Coin) (i : Fin n) :
    eligible I D a i ∈ Set.Icc (0 : ℝ) 1 :=
  D.mean_mem fun b _ ↦ prob_mem I (a b) i

private theorem prefix_floor (x p : Fin n → ℝ) (t : ℝ) (d : Fin n → ℕ)
    (σ : Rank n) (k : ℕ) :
    prefixPay x p (byDate d (List.ofFn σ)) k = t * capped k univ p +
      ∑ i, (x i - t) * p i * countMean (univ.erase i)
        (fun j ↦ if before d σ.symm j i then p j else 0) (vacancy k) := by
  have h := byDate_order d σ
  have hd : (byDate d (List.ofFn σ)).Nodup :=
    List.nodup_mergeSort.mpr (List.nodup_ofFn.mpr σ.injective)
  have e := prefixPay_one p _ hd k
  rw [prefixPay_eq _ _ _ _ _ h, byDate_all] at e
  rw [prefixPay_eq _ _ _ _ _ h, byDate_all, ← e, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

private theorem fixed_schedule (I : Instance n) (D : Law ℕ) (a : ℕ → ℝ → Coin)
    (t : ℝ) (d : Fin n → ℕ) (σ : Rank n) (k : ℕ) :
    (joint (fun i ↦ (I i).toLaw) fun x ↦
      play ((scheduled D a).atLabel d) x (byDate d (List.ofFn σ)) k []) =
    t * capped k univ (fun j ↦ rates I a j (d j)) +
    ∑ i, net I t (a (d i)) i * countMean (univ.erase i)
      (fun j ↦ if before d σ.symm j i then rates I a j (d j) else 0) (vacancy k) := by
  let A (j : Fin n) (x : ℝ) : ℝ := a (d j) x
  simp only [play_scheduled, prefix_floor _ _ t d σ k, joint_add, joint_sum, joint_mul, capped]
  congr 1
  · rw [joint_count _ _ A]
    rfl
  refine sum_congr rfl fun i _ ↦ ?_
  let P (j : Fin n) (x : ℝ) := if before d σ.symm j i then A j x else 0
  rw [joint_tag _ (notMem_erase i univ) (fun x ↦ (x-t) * A i x) P]
  have e (j) : (I j).toLaw.mean (P j) =
      if before d σ.symm j i then rates I a j (d j) else 0 := by
    by_cases h : before d σ.symm j i <;> simp [P, h, rates, prob, A]
  simp only [e]
  rfl

/-- For finite-support laws, a scheduled gate earns its floor times capped
utilization plus the average eligible surplus weighted by leave-one-out reach.
The identity holds for any floor, including those above some eligible prices. -/
theorem scheduled_reward (I : Instance n) (D : Law ℕ) (a : ℕ → ℝ → Coin)
    (k : ℕ) (t : ℝ) :
    (scheduled D a).reward I k = t * capped k univ (eligible I D a) +
      ∑ i, D.mean fun b ↦ net I t (a b) i * reach D k (rates I a) i b := by
  rw [Gate.sorted_dates, Gate.bucketReward, joint_comm]
  simp only [joint_uniform, fixed_schedule I D a t, joint_add, joint_sum, joint_mul]
  have he : joint (fun _ : Fin n ↦ D) (fun d ↦ capped k univ (fun j ↦ rates I a j (d j))) =
      capped k univ (eligible I D a) := by
    exact joint_count _ univ (rates I a) _
  simp only [uniform_add, uniform_const, uniform_sum]
  congr 1
  · exact congrArg (t * ·) he
  refine sum_congr rfl fun i _ ↦ ?_
  exact (uniform_reindex (Equiv.inv (Rank n)) _).trans
    (focal_reach D k (rates I a) i (fun b ↦ net I t (a b) i))

end KUnitProphet
