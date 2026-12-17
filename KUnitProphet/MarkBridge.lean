module

public import KUnitProphet.Pick

/-!
# Equality of marked selections with online play

The marked calculation respects the information constraints of the
policy. Refresh the head coordinate before exposing its private mark;
the recursive calls are evaluated on the unobserved tail.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

theorem joint_mean {α β : Type} (L : Fin n → Law α) (M : Law β)
    (f : (Fin n → α) → β → ℝ) :
    (joint L fun x ↦ M.mean (f x)) = M.mean fun a ↦ joint L (fun x ↦ f x a) := by
  simp only [joint, Law.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem play_atLabel_congr (g : Gate) (d : Fin n → ℕ) {x y : Fin n → ℝ}
    {l : List (Fin n)} (h : ∀ i ∈ l, x i = y i) (k : ℕ) (s t : History n) :
    play (g.atLabel d) x l k s = play (g.atLabel d) y l k t := by
  induction l generalizing k s t with
  | nil => rfl
  | cons i l ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hl := fun j hj ↦ h j (List.mem_cons_of_mem i hj)
      rw [play, play, h i List.mem_cons_self, ih hl k _ ((i, y i, true) :: t),
        ih hl (k+1) _ ((i, y i, false) :: t)]
      rfl

private theorem play_refresh (g : Gate) (d : Fin n → ℕ) (x : Fin n → ℝ)
    {i : Fin n} {l : List (Fin n)} (hi : i ∉ l) (k : ℕ) (v : ℝ) :
    play (g.atLabel d) (Function.update x i v) (i :: l) (k+1) [] =
      (g.pass (d i) (k+1) v : ℝ) * (v + play (g.atLabel d) x l k []) +
        (1 - (g.pass (d i) (k+1) v : ℝ)) * play (g.atLabel d) x l (k+1) [] := by
  have he (j) (hj : j ∈ l) : Function.update x i v j = x j :=
    Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) ..
  rw [play, Function.update_self, play_atLabel_congr g d he k _ [],
    play_atLabel_congr g d he (k+1) _ []]
  rfl

namespace Anchor.Pool

variable {I : Instance n} {k : ℕ} {A : Anchor I k} (P : Pool A)

/-- In any fixed order without repetitions and with the dates fixed, independent
private marks induce exactly the same expected payoff as the gate's fresh coins. -/
theorem mark_play (D : Law ℕ) (G : Guard) (d : Fin n → ℕ)
    (l : List (Fin n)) (hl : l.Nodup) (r : ℕ) :
    (joint (fun i ↦ (I i).toLaw) fun x ↦ play ((P.guarded D G).atLabel d) x l r []) =
    joint P.draw fun w ↦ pickedPay G d w l r := by
  induction l generalizing r with
  | nil => simp [play, pickedPay, pick, joint_const]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    cases r with
    | zero => simp [play, pickedPay, joint_const]
    | succ r =>
      rw [joint_refresh _ i, joint_refresh P.draw i]
      simp only [play_refresh _ d _ hi, pickedPay_update _ d _ hi, P.mean_draw, P.coin_identity D,
        joint_mean, joint_add, joint_mul, joint_const, ih hl]

/-- Averaging a marked path over independent dates and the uniform order
within dates gives the original reward of the capacity-dependent gate. -/
theorem mark_reward (D : Law ℕ) (G : Guard) :
    (P.guarded D G).reward I k =
    joint P.draw fun w ↦ joint (fun _ : Fin n ↦ D) fun d ↦
      uniform fun σ : Rank n ↦ pickedPay G d w (byDate d (List.ofFn σ)) k := by
  rw [Gate.sorted_dates, Gate.bucketReward, joint_comm, joint_comm P.draw]
  congr 1
  funext d
  rw [joint_uniform, joint_uniform]
  congr 1
  funext σ
  exact P.mark_play D G d _ (List.nodup_mergeSort.mpr (List.nodup_ofFn.mpr σ.injective)) k

theorem closed_reward (D : Law ℕ) :
    (P.guarded D closedGuard).reward I k = A.gate.reward I k := by
  let π : Policy n := fun _ _ _ x ↦ cut A.t A.r x
  have e (d : Fin n → ℕ) : (P.guarded D closedGuard).policy d = π := rfl
  have f (d : Fin n → ℕ) : A.gate.policy d = π := rfl
  simp only [Gate.reward, e, f, joint_const]

end Anchor.Pool
end KUnitProphet
