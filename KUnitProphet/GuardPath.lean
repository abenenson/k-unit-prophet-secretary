module

public import KUnitProphet.PrefixSlots
public import KUnitProphet.OrderDate
public import KUnitProphet.Variance

/-!
# Pathwise tests for the moving reserve

A candidate is a filler in a positive date bucket. The guard opens
when the remaining capacity strictly exceeds the threshold for that bucket.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Static qualifiers. -/
def bases (m : Fin n → Mark) := univ.filter fun i ↦ m i = .base

/-- Filler candidates in the final part of the clock. -/
def candidates (d : Fin n → ℕ) (m : Fin n → Mark) :=
  univ.filter fun i ↦ m i = .fill ∧ 0 < d i

/-- Static qualifiers at or after the beginning of a given bucket. -/
def suffix (d : Fin n → ℕ) (m : Fin n → Mark) (b : ℕ) :=
  univ.filter fun i ↦ m i = .base ∧ b ≤ d i

/-- Static qualifiers strictly after a given bucket. -/
def future (d : Fin n → ℕ) (m : Fin n → Mark) (b : ℕ) :=
  univ.filter fun i ↦ m i = .base ∧ b < d i

/-- The moving capacity guard with its schedule of thresholds. -/
def protect (B : ℕ → ℝ) : Guard := fun b r ↦ decide (0 < b ∧ B b < r)

/-- A label with a one-date certificate of possible displacement. -/
def risky (B : ℕ → ℝ) (d : Fin n → ℕ) (m : Fin n → Mark) :=
  (candidates d m).filter fun i ↦ B (d i) < (suffix d m (d i)).card

/-- An ordered tape lists every label once, in nondecreasing bucket order. -/
structure Ordered (d : Fin n → ℕ) (l : List (Fin n)) : Prop where
  nodup : l.Nodup
  all : ∀ i, i ∈ l
  sorted : l.Pairwise fun i j ↦ d i ≤ d j

theorem ordered_date (d : Fin n → ℕ) (σ : Rank n) : Ordered d (byDate d (List.ofFn σ)) := by
  refine ⟨List.nodup_mergeSort.mpr (List.nodup_ofFn.mpr σ.injective), ?_, ?_⟩
  · intro i
    rw [← List.mem_toFinset, byDate_all]
    exact mem_univ _
  · refine (byDate_order d σ).imp ?_
    intro i j h
    exact h.elim (fun h ↦ h.le) (fun h ↦ h.1.le)

variable {d : Fin n → ℕ} {m : Fin n → Mark} {l : List (Fin n)}
  {B : ℕ → ℝ} {k : ℕ} {i : Fin n}

@[simp] theorem mem_bases : i ∈ bases m ↔ m i = .base := by simp [bases]

@[simp] theorem mem_candidates :
    i ∈ candidates d m ↔ m i = .fill ∧ 0 < d i := by simp [candidates]

theorem chosen_kind (hi : i ∈ pick (protect B) d m l k) :
    i ∈ bases m ∨ i ∈ candidates d m := by
  rcases pick_type hi with h | ⟨e, r, h⟩
  · exact .inl (mem_bases.mpr h)
  · exact .inr (mem_candidates.mpr ⟨e, (of_decide_eq_true h).1⟩)

theorem closed_base (hi : i ∈ pick closedGuard d m l k) : i ∈ bases m := by
  rcases pick_type hi with h | ⟨_, _, h⟩
  · exact mem_bases.mpr h
  · contradiction

/-- Enough slack in the final counts, together with the strictly later static
offers, ensures a candidate is selected. No independence is used here. -/
theorem picked_of_slack (hl : Ordered d l) (hi : i ∈ candidates d m)
    (hb : 0 ≤ B (d i))
    (h : B (d i) + (bases m).card + (candidates d m).card <
      (k:ℝ) + (future d m (d i)).card) :
    i ∈ pick (protect B) d m l k := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp (hl.all i)
  let F := future d m (d i)
  let W := pick (protect B) d m s k
  have hf : F ⊆ bases m := fun j hj ↦ mem_bases.mpr (mem_filter.mp hj).2.1
  have he : W ⊆ (bases m \ F) ∪ candidates d m := by
    intro j hj
    rcases chosen_kind hj with h | h
    · refine mem_union.mpr (.inl (mem_sdiff.mpr ⟨h, ?_⟩))
      have hd := (List.pairwise_append.mp hl.sorted).2.2 j (pick_mem hj) i List.mem_cons_self
      exact fun hm ↦ hd.not_gt (mem_filter.mp hm).2.2
    · exact mem_union.mpr (.inr h)
  have hw := (card_le_card he).trans (card_union_le ..)
  have hg : W.card + F.card ≤ (bases m).card + (candidates d m).card := by
    have hc := card_sdiff_add_card_eq_card hf
    omega
  have hm : B (d i) + W.card < (k : ℝ) := by
    have hr : (W.card : ℝ) + F.card ≤ (bases m).card + ((candidates d m).card:ℝ) :=
      by exact_mod_cast hg
    unfold F at hr
    linarith
  have hs : W.card < k := by exact_mod_cast (by linarith : (W.card:ℝ) < k)
  obtain ⟨h₁, h₂⟩ := mem_candidates.mp hi
  apply (pick_at _ _ _ hl.nodup _).mpr
  change 0 < k-W.card ∧ passes _ _ (k-W.card) _ = true
  rw [h₁, passes, protect, decide_eq_true_eq]
  exact ⟨Nat.sub_pos_of_lt hs, h₂, by rw [Nat.cast_sub hs.le]; linarith⟩

end KUnitProphet
