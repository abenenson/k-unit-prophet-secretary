module

public import KUnitProphet.Orders

/-!
# Private position schedules and independent label dates

The date list used by the policy is drawn before play. For analysis we can
instead draw a bucket per label and order the labels by bucket, breaking ties
by an independent uniform permutation.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Sort labels by their bucket, preserving the input order among equal buckets. -/
def byDate (d : Fin n → ℕ) (l : List (Fin n)) : List (Fin n) :=
  l.mergeSort fun i j ↦ decide (d i ≤ d j)

/-- Sorting commutes with assigning names to the sampled positions. -/
theorem byDate_map (t : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    byDate (t ∘ σ.symm) (List.ofFn σ) =
      (byDate t (List.ofFn id)).map σ := by
  have h : List.ofFn σ = (List.ofFn (id : Fin n → Fin n)).map σ := by
    rw [List.map_ofFn]
    rfl
  rw [h, byDate, byDate]
  exact (List.map_mergeSort (fun a _ b _ ↦ by simp)).symm

/-- The date sequence on an ordered list of labels. -/
theorem byDate_dates (d : Fin n → ℕ) (l : List (Fin n)) :
    (byDate d l).map d = (l.map d).mergeSort := by
  exact List.map_mergeSort (fun _ _ _ _ ↦ rfl)

namespace Gate

/-- Evaluate a gate with its date attached to the arriving label. -/
def atLabel (g : Gate) (d : Fin n → ℕ) : Policy n :=
  fun _ r i v ↦ g.pass (d i) r v

/-- Assign iid date buckets to labels, then use an independent uniform permutation
as the order within the buckets. The gate sees only the current bucket. -/
def bucketReward (g : Gate) (I : Instance n) (k : ℕ) : ℝ :=
  joint (fun i ↦ (I i).toLaw) fun x ↦
    joint (fun _ : Fin n ↦ g.dates) fun d ↦
      uniform fun σ : Equiv.Perm (Fin n) ↦
        play (g.atLabel d) x (byDate d (List.ofFn σ)) k []

private theorem same_dates (g : Gate) (x : Fin n → ℝ) (t d : Fin n → ℕ)
    (l : List (Fin n)) (k : ℕ) (h : History n)
    (he : l.map d = (List.ofFn t).mergeSort.drop h.length) :
    play (g.atLabel d) x l k h = play (g.policy t) x l k h := by
  induction l generalizing k h with
  | nil => rfl
  | cons i l ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hd := congrArg (fun u : List ℕ ↦ u[0]?) he
      simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_drop,
        Nat.add_zero] at hd
      have hs := congrArg (List.drop 1) he
      simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.drop_drop] at hs
      have hp : g.atLabel d h (k+1) i (x i) = g.policy t h (k+1) i (x i) := by
        simp [atLabel, policy, List.getD, ← hd]
      rw [play, play, hp, ih k ((i, x i, true) :: h) hs, ih (k+1) ((i, x i, false) :: h) hs]

private theorem sort_path (g : Gate) (x : Fin n → ℝ) (t : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    play (g.atLabel (t ∘ σ.symm)) x (byDate (t ∘ σ.symm) (List.ofFn σ)) k [] =
    play (g.policy t) x ((byDate t (List.ofFn id)).map σ) k [] := by
  rw [← byDate_map]
  apply same_dates
  rw [byDate_dates, List.map_ofFn, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rfl

/-- For a fixed prize vector, transfer all dates from labels to positions. -/
theorem sort_sample (g : Gate) (x : Fin n → ℝ) (k : ℕ) :
    (joint (fun _ : Fin n ↦ g.dates) fun d ↦
      uniform fun σ : Equiv.Perm (Fin n) ↦
        play (g.atLabel d) x (byDate d (List.ofFn σ)) k []) =
    (joint (fun _ : Fin n ↦ g.dates) fun t ↦
      uniform fun σ : Equiv.Perm (Fin n) ↦ play (g.policy t) x (List.ofFn σ) k []) := by
  let f (t : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :=
    play (g.policy t) x ((byDate t (List.ofFn id)).map σ) k []
  refine Eq.trans (b := joint (fun _ : Fin n ↦ g.dates) (fun t ↦ uniform (f t))) ?_ ?_
  · rw [joint_uniform, joint_uniform]
    congr 1
    funext σ
    rw [← joint_reindex g.dates σ.symm]
    exact congrArg (joint _) (funext fun t ↦ g.sort_path x t σ k)
  · congr 1
    funext t
    exact uniform_order (List.mergeSort_perm (List.ofFn id) _)
      (fun l ↦ play (g.policy t) x l k [])

/-- For every finite-support instance and capacity, drawing and sorting private dates
before the independent uniform order gives exactly the reward of assigning independent
date buckets to labels and using uniform order within buckets. Both evaluations use
the same gate and the same fresh acceptance coins. -/
theorem sorted_dates (g : Gate) (I : Instance n) (k : ℕ) :
    g.reward I k = g.bucketReward I k := by
  unfold reward KUnitProphet.reward bucketReward
  rw [joint_comm]
  exact congrArg (joint _) (funext fun x ↦ (g.sort_sample x k).symm)

end Gate

end KUnitProphet
