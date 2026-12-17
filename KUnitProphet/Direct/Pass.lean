module

public import KUnitProphet.Direct.Shortage

/-!
# Serving a tagged filler

Count all other statics through the end of its bucket and all other
late fillers. A single disjoint test at each label makes this sum
Bernoulli, even though the two counts need not be independent.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {n k : ℕ} {I : Instance n} {A : Anchor I k} (P : A.Pool) (D : Law ℕ)

/-- Probability of a late date. Bucket zero is the early period. -/
def late := D.mean fun b ↦ bit (0 < b)

/-- Right endpoint of the date bucket b. -/
def through (b : ℕ) := D.mean fun c ↦ bit (c ≤ b)

/-- Probability of static vacancy at the anchor. -/
def free (A : Anchor I k) := countMean univ A.p (vacancy k)

/-- Normalized expected static shortage. -/
def eta (k : ℕ) := (1-gamma k) * Real.sqrt k

theorem spare_scale (k : ℕ) : Anchor.vacancyMean k = eta k * Real.sqrt k := by
  rw [eta, mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg k), mul_comm, Anchor.vacancyMean]

theorem through_mem (b : ℕ) : through D b ∈ Set.Icc (0:ℝ) 1 :=
  D.mean_mem fun _ _ ↦ ⟨bit_nn _, bit_le_one _⟩

theorem late_nn : 0 ≤ late D := D.mean_nn fun _ _ ↦ bit_nn _

theorem test_mean (i : Fin n) (a : Mark) (Q : ℕ → Prop) [DecidablePred Q] :
    (P.trials D i).mean (fun u ↦ bit (u.1.2 = a ∧ Q u.2)) =
    D.mean (fun b ↦ bit (Q b)) * (P.draw i).mean (fun v ↦ bit (v.2 = a)) := by
  rw [Anchor.Pool.trials, Law.mean_pair, ← Law.mean_mul]
  apply Law.mean_congr
  intro v _
  by_cases h : v.2 = a <;> simp [bit, h]

/-- Count on any set of independent rival labels, with arbitrary local tests. -/
theorem count_filter {α : Type} (L : Fin n → Law α) (S : Finset (Fin n))
    (Q : Fin n → α → Prop) [∀ i, DecidablePred (Q i)] (f : ℕ → ℝ) :
    (joint L fun w ↦ f (S.filter fun j ↦ Q j (w j)).card) =
      countMean S (fun i ↦ (L i).mean fun u ↦ bit (Q i u)) f := by
  rw [← joint_count L S (fun i u ↦ bit (Q i u)) f]
  refine joint_congr _ fun w _ ↦ ?_
  unfold bit
  rw [countMean_filter S (fun j ↦ Q j (w j)) (fun _ ↦ 1), countMean_one]

/-- Either a static offer through b or a filler anywhere in the late period. -/
def busy (b : ℕ) (u : Trial) : Prop :=
  (u.1.2 = .base ∧ u.2 ≤ b) ∨ (u.1.2 = .fill ∧ 0 < u.2)

instance (b : ℕ) : DecidablePred (busy b) := fun u ↦ by unfold busy; infer_instance

/-- Probability of one potential rival. -/
def load (b : ℕ) (j : Fin n) := through D b * A.p j + late D * P.q j

theorem busy_mean (b : ℕ) (j : Fin n) :
    (P.trials D j).mean (fun u ↦ bit (busy b u)) = load P D b j := by
  have he (u : Trial) : bit (busy b u) =
      bit (u.1.2 = .base ∧ u.2 ≤ b) + bit (u.1.2 = .fill ∧ 0 < u.2) := by
    cases h : u.1.2 <;> simp [busy, h]
  simp only [he, Law.mean_add, test_mean P D j .base (· ≤ b),
    test_mean P D j .fill (0 < ·), P.mean_base, P.mean_fill]
  rfl

theorem load_mem (b : ℕ) (j : Fin n) : load P D b j ∈ Set.Icc (0:ℝ) 1 := by
  rw [← busy_mean]
  exact Law.mean_mem _ fun _ _ ↦ ⟨bit_nn _, bit_le_one _⟩

/-- Guard comparing the free slots with an integer reserve. At least
B b + 1 slots must remain when considering a filler in bucket b. -/
def guard (B : ℕ → ℕ) := protect (fun b ↦ (B b:ℝ))

/-- A sufficient condition depending on the other labels only. -/
def room (B : ℕ → ℕ) (k : ℕ) (i : Fin n) (b : ℕ) (w : Fin n → Trial) :=
  vacancy (k-B b) ((univ.erase i).filter fun j ↦ busy b (w j)).card

/-- The actual selected prefix is contained in the rival count. -/
theorem room_picked (B : ℕ → ℕ) (w : Fin n → Trial) (i : Fin n)
    (hm : (w i).1.2 = .fill) (hb : 0 < (w i).2)
    {l : List (Fin n)} (hl : Ordered (dates w) l) :
    room B k i (w i).2 w ≤ bit (i ∈ pick (guard B) (dates w) (flags w) l k) := by
  apply bit_le
  intro h
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (hl.all i)
  let W := pick (guard B) (dates w) (flags w) s k
  have hs : W ⊆ (univ.erase i).filter (fun j ↦ busy (w i).2 (w j)) := by
    intro j hj
    have hj' := pick_mem hj
    have hn := (List.nodup_append.mp hl.nodup).2.2 j hj' i List.mem_cons_self
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hn, mem_univ _⟩, ?_⟩
    rcases chosen_kind hj with h₁ | h₁
    · exact .inl ⟨mem_bases.mp h₁,
        (List.pairwise_append.mp hl.sorted).2.2 j hj' i List.mem_cons_self⟩
    · exact .inr (mem_candidates.mp h₁)
  have hw : W.card < k-B (w i).2 := (card_le_card hs).trans_lt h
  apply (pick_at _ _ _ hl.nodup _).mpr
  change 0 < k-W.card ∧ passes _ (w i).2 (k-W.card) (w i).1.2 = true
  rw [hm, passes, guard, protect, decide_eq_true_eq, Nat.cast_lt]
  exact ⟨by omega, hb, by omega⟩

/-- The focal offer is fixed. Restore an independent trial there to bound
the rival vacancy from below, thin statics through b and add the filler mass. -/
theorem pass_bound (B : ℕ → ℕ) (i : Fin n) (b : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (h : a * Real.sqrt k ≤ through D b * (eta k * Real.sqrt k) -
      (through D b * k - ↑(k-B b)) * free A - late D * ∑ j, P.q j) :
    phi a ≤ joint (P.trials D) (room B k i b) := by
  unfold room
  rw [count_filter _ _ (fun _ ↦ busy b)]
  simp only [busy_mean]
  have hp := fun j (_ : j ∈ univ) ↦ load_mem P D b j
  refine le_trans ?_ (vacancy_erase _ hp (mem_univ i))
  apply shortage_prob A.pos (Nat.sub_le _ _) hp ha
  have ht := through_mem D b
  have he := prefix_shortage k (k-B b) (S := univ) (fun j _ ↦ A.mem j) ht
  rw [A.spare_mean, spare_scale] at he
  have hl (j : Fin n) (_ : j ∈ univ) : through D b * A.p j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ht.1 (A.mem j).1, (mul_le_of_le_one_left (A.mem j).1 ht.2).trans (A.mem j).2⟩
  have hu := add_fillers (k-B b) hl (q := fun j ↦ late D * P.q j)
    (fun j _ ↦ mul_nonneg (late_nn D) (P.mem j).1) (fun j _ ↦ (hp j (mem_univ j)).2)
  rw [← mul_sum] at hu
  exact h.trans ((sub_le_sub he le_rfl).trans hu)

theorem room_update (B : ℕ → ℕ) (k : ℕ) (i : Fin n) (b : ℕ) (w : Fin n → Trial) (u : Trial) :
    room B k i b (Function.update w i u) = room B k i b w := by
  unfold room
  have he := filter_congr (s := univ.erase i)
    (p := fun j ↦ busy b (Function.update w i u j)) (q := fun j ↦ busy b (w j))
    (fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1])
  rw [he]

/-- Conditional probability of selection on a fixed marked and dated tape,
averaging just the tie-breaking order. -/
def chance (G : Guard) (k : ℕ) (i : Fin n) (w : Fin n → Trial) :=
  uniform fun σ : Rank n ↦ bit (i ∈ pick G (dates w) (flags w)
    (byDate (dates w) (List.ofFn σ)) k)

theorem uniform_le {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ i, f i ≤ g i) :
    uniform f ≤ uniform g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ h i) (by positivity)

theorem chance_nn (G : Guard) (k : ℕ) (i : Fin n) (w : Fin n → Trial) :
    0 ≤ chance G k i w :=
  (uniform_const (α := Rank n) 0).symm.le.trans (uniform_le fun _ ↦ bit_nn _)

/-- Fix any filler price, label and positive bucket. The pass bound concerns
actual selection by the capacity guard, including all earlier filler decisions.
The focal draw is overwritten, so even zero-mass tags cause no division. -/
theorem tag_pass (B : ℕ → ℕ) (i : Fin n) (u : Trial) (hu : u.1.2 = .fill) (hb : 0 < u.2)
    {a : ℝ} (ha : 0 ≤ a)
    (h : a * Real.sqrt k ≤ through D u.2 * (eta k * Real.sqrt k) -
      (through D u.2 * k - ↑(k-B u.2)) * free A - late D * ∑ j, P.q j) :
    phi a ≤ joint (P.trials D) (fun w ↦ chance (guard B) k i (Function.update w i u)) := by
  refine (pass_bound P D B i u.2 ha h).trans (joint_mono _ fun w _ ↦ ?_)
  refine (uniform_const (α := Rank n) _).symm.le.trans (uniform_le fun σ ↦ ?_)
  have he := room_picked (k := k) B (Function.update w i u) i (by simpa using hu)
    (by simpa using hb) (ordered_date _ σ)
  rwa [Function.update_self, room_update] at he

end KUnitProphet.Direct
