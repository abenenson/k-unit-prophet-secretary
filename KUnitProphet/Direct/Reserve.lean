module

public import KUnitProphet.Direct.Pair

/-!
# The common reserve bound

The same formula prices late gains and static losses for both the
single late bucket and the moving reserve.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {n k : ℕ} {I : Instance n} {A : Anchor I k} (P : A.Pool) (D : Law ℕ)

theorem late_pairs (j : Fin n) {u : Ticket} (hu : u.2 = .base) :
    (joint (P.trials D) fun w ↦
      ((candidates (dates (force j u w)) (flags (force j u w))).card.descFactorial 2 : ℝ))
      ≤ (late D * ∑ i, P.q i)^2 := by
  simp only [hits_candidates, force, hits_update _ _ _ (mem_univ j), hu, reduceCtorEq,
    false_and, ↓reduceIte, add_zero]
  let f (i : Fin n) := late D * P.q i
  have hf (i : Fin n) : f i ∈ Set.Icc (0:ℝ) 1 := by
    have he : f i = (P.trials D i).mean (fun v ↦ bit (v.1.2 = .fill ∧ 0 < v.2)) := by
      rw [test_mean P D i .fill (0 < ·), P.mean_fill]
      rfl
    rw [he]
    exact Law.mean_mem _ fun _ _ ↦ ⟨bit_nn _, bit_le_one _⟩
  unfold hits
  rw [count_filter _ _ (fun _ (v : Trial) ↦ v.1.2 = .fill ∧ 0 < v.2)
    (fun q ↦ (q.descFactorial 2:ℝ))]
  simp only [test_mean P D _ .fill (0 < ·), P.mean_fill]
  refine (fm_two_le (S := univ.erase j) (fun i _ ↦ hf i)).trans ?_
  rw [mul_sum]
  exact pow_le_pow_left₀ (sum_nonneg fun i _ ↦ (hf i).1)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ (hf i).1) _

variable {B : ℕ → ℕ} {T a : ℝ}

/-- Loss fraction at expected late count m and conditional tail bound T. -/
def rate (k : ℕ) (m T : ℝ) := (k*m*T + m^2) * ((k:ℝ)^2)⁻¹

theorem price_charge (ht : Tail D B k T) (ht₀ : 0 ≤ T) (j : Fin n) :
    joint (P.trials D) (loses B k j) ≤
      net I 0 (cut A.t A.r) j * rate k (late D * ∑ i, P.q i) T := by
  rw [← P.mean_base_price, ← Law.mean_mul_right, condition_ticket P D j]
  refine Law.mean_mono _ fun u hu ↦ ?_
  have he (w) : tagged .base (force j u w j) = u.1 * bit (u.2 = .base) := by
    simp [tagged, force]
  simp only [loses, he, joint_mul]
  by_cases h : u.2 = .base
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (P.draw_nn hu) (bit_nn _))
    unfold cost rate
    rw [joint_mul_right, joint_add, joint_mul, joint_sum, mul_assoc (k:ℝ)]
    refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ?_
      (by positivity)) (late_pairs P D j h)) (by positivity)
    refine (sum_le_sum fun i _ ↦ static_exposure P D ht ht₀ i j h).trans_eq ?_
    rw [← sum_mul, ← mul_sum]
  · simp [h, bit]

/-- The normalized shortage lower bound holds for every late bucket in the support. -/
def Space (B : ℕ → ℕ) (a : ℝ) :=
  ∀ b ∈ D.support, 0 < b → a * Real.sqrt k ≤ through D b * (eta k * Real.sqrt k) -
      (through D b * k - ↑(k-B b)) * free A - late D * ∑ j, P.q j

theorem earn_label (ha : 0 ≤ a) (hs : Space P D B a) (i : Fin n) :
    late D * net I 0 P.extra i * phi a ≤ joint (P.trials D) (earns B k i) := by
  have he : (P.trials D i).mean (fun u ↦ u.1.1 * bit (u.1.2 = .fill ∧ 0 < u.2)) =
      late D * net I 0 P.extra i := by
    rw [Anchor.Pool.trials, Law.mean_pair, ← P.mean_fill_price, ← Law.mean_mul]
    apply Law.mean_congr
    intro v _
    dsimp only
    rw [Law.mean_mul]
    by_cases h : v.2 = .fill
    · simp [h, late, mul_comm]
    · simp [h, bit]
  rw [← he, ← Law.mean_mul_right, joint_condition _ i]
  refine Law.mean_mono _ fun u hu ↦ ?_
  have hx := P.draw_nn (mem_product.mp hu).1
  simp only [earns, tagged, Function.update_self, joint_mul]
  by_cases h : u.1.2 = Mark.fill ∧ 0 < u.2
  · rw [bit_true h, bit_true h.1, mul_one]
    exact mul_le_mul_of_nonneg_left
      (tag_pass P D B i u h.1 h.2 ha (hs u.2 (mem_product.mp hu).2 h.2)) hx
  · rw [bit_false h, mul_zero, zero_mul]
    refine mul_nonneg (mul_nonneg hx (bit_nn _)) ?_
    exact (joint_const (P.trials D) 0).symm.le.trans (joint_mono _ fun _ _ ↦ chance_nn ..)

/-- Expected late candidates per square root of capacity. -/
def intensity : ℝ := 0.00222

theorem intensity_pos : 0 < intensity := by norm_num [intensity]

/-- An optional offer can only qualify at or above the stated price. -/
def Floor (price : ℝ) := ∀ x, x < price → (P.extra x : ℝ) = 0

theorem gain {v : ℝ} (hf : Floor P v) (ha : 0 ≤ a) (hp : 0 ≤ phi a)
    (hs : Space P D B a) :
    (late D * ∑ i, P.q i) * v * phi a ≤ ∑ i, joint (P.trials D) (earns B k i) := by
  have he (i : Fin n) : v * P.q i ≤ net I 0 P.extra i := by
    unfold Anchor.Pool.q prob net
    rw [← Law.mean_mul]
    refine Law.mean_mono _ fun x _ ↦ ?_
    rw [sub_zero]
    rcases le_or_gt v x with h | h
    · exact mul_le_mul_of_nonneg_right h (P.extra x).property.1
    · rw [hf x h, mul_zero, mul_zero]
  refine le_trans ?_ (sum_le_sum fun i _ ↦ earn_label P D ha hs i)
  rw [← sum_mul, ← mul_sum, mul_assoc (late D) _ v]
  apply mul_le_mul_of_nonneg_right _ hp
  apply mul_le_mul_of_nonneg_left _ (late_nn D)
  rw [mul_comm, mul_sum]
  exact sum_le_sum fun i _ ↦ he i

private theorem normalize_rate (k : ℕ) (hk : 0 < k) (L c t p : ℝ) :
    intensity * Real.sqrt k * (L*c/k) * p -
      L * rate k (intensity * Real.sqrt k) t =
      L / Real.sqrt k * (intensity * (c*p - t - intensity/Real.sqrt k)) := by
  have h : 0 < Real.sqrt k := by positivity
  unfold rate
  generalize hx : Real.sqrt k = x at *
  have he : x^2 = (k:ℝ) := hx ▸ Real.sq_sqrt (Nat.cast_nonneg k)
  rw [← he]
  field_simp
  ring

/-- Scaled gain over the static policy, uniformly for any finite calendar
satisfying the pass and suffix estimates. The last term covers the second
factorial moment in the random denominator correction. -/
theorem reserve_payoff (ht : Tail D B k T) (ht₀ : 0 ≤ T)
    (hm : late D * ∑ i, P.q i = intensity * Real.sqrt k)
    {c : ℝ} (hf : Floor P (A.L*c/k)) (ha : 0 ≤ a) (hp : 0 ≤ phi a)
    (hs : Space P D B a) :
    A.L / Real.sqrt k * (intensity * (c*phi a - T - intensity/Real.sqrt k)) ≤
      (P.guarded D (guard B)).reward I k - A.gate.reward I k := by
  have h := ledger P D B
  rw [sum_sub_distrib] at h
  refine le_trans ?_ h
  rw [← normalize_rate k A.pos, ← hm]
  refine sub_le_sub (gain P D hf ha hp hs) ((sum_le_sum fun i _ ↦
    price_charge P D ht ht₀ i).trans ?_)
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right A.price_le ?_
  rw [hm]
  have := intensity_pos
  unfold rate
  positivity

end KUnitProphet.Direct
