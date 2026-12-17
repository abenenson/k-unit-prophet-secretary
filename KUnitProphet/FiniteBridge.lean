module

public import KUnitProphet.Draw
public import KUnitProphet.Bellman
public import KUnitProphet.Sampling

/-!
# From the finite permutation game to the Bellman equation

Reveal only the next label and refresh its offer independently.
The accepted and rejected continuations both see that same offer.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

variable (I : Instance n) (π : Policy n)

private theorem play_update (x : Fin n → ℝ) (i : Fin n) (v : ℝ)
    (l : List (Fin n)) (hi : i ∉ l) (r : ℕ) (h : History n) :
    play π (Function.update x i v) l r h = play π x l r h := by
  induction l generalizing r h with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hne, hl⟩ := not_or.mp (mt List.mem_cons.mpr hi)
    cases r with
    | zero => rfl
    | succ r => simp only [play, Function.update_of_ne (Ne.symm hne), ih hl]

/-- For a fixed fresh offer, split the average over remaining orders into
two continuations. Both retain this offer in the observed history and
ignore its old coordinate in the price vector. -/
theorem first_draw (m : ℕ) (S : Finset (Fin n)) (hs : S.card = m)
    (i : Fin n) (hi : i ∉ S) (x : Fin n → ℝ) (v : ℝ) (r : ℕ) (h : History n) :
    draw m S (fun l ↦ play π (Function.update x i v) (i :: l) (r+1) h) =
    Bellman.mix (π h (r+1) i v)
      (v + draw m S (fun l ↦ play π x l r ((i, v, true) :: h)))
      (draw m S (fun l ↦ play π x l (r+1) ((i, v, false) :: h))) := by
  let f (l : List (Fin n)) := Bellman.mix (π h (r+1) i v)
    (v + play π x l r ((i, v, true) :: h)) (play π x l (r+1) ((i, v, false) :: h))
  refine (draw_congr _ f ?_ hs).trans ?_
  · intro l _ he
    have hl : i ∉ l := by rw [← List.mem_toFinset, he]; exact hi
    simp only [play, Function.update_self, play_update π x i v l hl, f, Bellman.mix]
  · simp only [f, Bellman.mix, draw_add, draw_mul, draw_const hs]

/-- The finite product integral of the policy payoff under successive draws
is its iterated expectation with a fresh offer at each visited label. -/
theorem draw_eval (m : ℕ) (S : Finset (Fin n)) (hs : S.card = m) (r : ℕ) (h : History n) :
    (joint (fun j ↦ (I j).toLaw) fun x ↦ draw m S (fun l ↦ play π x l r h)) =
      Bellman.eval (means I) π m S r h := by
  induction m generalizing S r h with
  | zero => simp only [draw, play, joint_const, Bellman.eval]
  | succ m ih =>
    cases r with
    | zero =>
      have hz (x : Fin n → ℝ) (l : List (Fin n)) : play π x l 0 h = 0 := by cases l <;> rfl
      simp only [hz, draw_const hs, joint_const, Bellman.eval]
    | succ r =>
      rw [Bellman.eval]
      simp only [draw, div_eq_mul_inv, joint_mul_right, joint_sum]
      congr 1
      refine sum_congr rfl fun i hi ↦ ?_
      have he : (S.erase i).card = m := by rw [card_erase_of_mem hi, hs]; rfl
      rw [joint_refresh _ i]
      simp only [first_draw π m _ he i (notMem_erase i S), means, Law.mean, joint_sum,
        Bellman.mix, joint_mul, joint_add, joint_const, ih _ he]

/-- Exact agreement for every original policy, including history-dependent
coins, between the permutation game and the next-label recursion. -/
theorem reward_eq_eval (k : ℕ) :
    reward I k π = Bellman.eval (means I) π n univ k [] := by
  rw [← draw_eval I π n univ (by simp)]
  simp only [draw_univ]
  rfl

/-- The supremum in the finite-support game is exactly the subset Bellman value. -/
theorem online_eq_bellman (k : ℕ) : online I k = bellman I n univ k := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨Bellman.optimal (means I), ?_⟩, ?_⟩
  · rw [reward_eq_eval]
    exact Bellman.optimal_eval _ n k [] (by simp [Bellman.remaining])
  · rintro _ ⟨ρ, rfl⟩
    rw [reward_eq_eval]
    exact eval_le_bellman ..

end KUnitProphet
