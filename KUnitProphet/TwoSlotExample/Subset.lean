module

public import KUnitProphet.TwoSlotExample.Levels
public import KUnitProphet.Bounds

/-!
# Offline selection of distinct labels

`topK_eq_top` relates subset maximization to the two integer registers
on each path. Tied prices at different labels can occupy both slots.
-/

@[expose] public noncomputable section

namespace KUnitProphet.TwoSlotExample.Layer

open Finset

variable {N : ℕ}

private def Best (x : Fin N → ℝ) (S : Finset (Fin N)) (k : ℕ) (v : ℝ) : Prop :=
  (∃ A ⊆ S, A.card ≤ k ∧ ∑ i ∈ A, x i = v) ∧
    ∀ A ⊆ S, A.card ≤ k → ∑ i ∈ A, x i ≤ v

private theorem best_empty (x : Fin N → ℝ) (k : ℕ) : Best x ∅ k 0 := by
  simp [Best]

private theorem best_zero (x : Fin N → ℝ) (S : Finset (Fin N)) : Best x S 0 0 := by
  simp +contextual [Best]

private theorem best_insert {x : Fin N → ℝ} {S : Finset (Fin N)} {k : ℕ}
    {i : Fin N} (hi : i ∉ S) {u v : ℝ} (hu : Best x S k u) (hv : Best x S (k+1) v) :
    Best x (insert i S) (k+1) (max v (x i + u)) := by
  constructor
  · rcases le_total v (x i + u) with h | h
    · obtain ⟨A, ha, hc, he⟩ := hu.1
      have hia : i ∉ A := fun hm ↦ hi (ha hm)
      refine ⟨insert i A, insert_subset_insert i ha, ?_, ?_⟩
      · rw [card_insert_of_notMem hia]
        exact Nat.succ_le_succ hc
      · rw [sum_insert hia, he, max_eq_right h]
    · obtain ⟨A, ha, hc, he⟩ := hv.1
      exact ⟨A, ha.trans (subset_insert i S), hc, he.trans (max_eq_left h).symm⟩
  · intro A ha hc
    have he := subset_insert_iff.mp ha
    by_cases hm : i ∈ A
    · rw [← add_sum_erase A x hm]
      apply le_max_of_le_right
      exact add_le_add_right (hu.2 _ he (by rw [card_erase_of_mem hm]; omega)) _
    · rw [erase_eq_of_notMem hm] at he
      exact le_max_of_le_left (hv.2 A he hc)

/-- Integer marks in a specified label order. We use this only at integer-valued offers. -/
def values (l : List (Fin N)) (x : Fin N → ℝ) : List ℕ :=
  l.map fun i ↦ ⌊x i⌋₊

private theorem best_pair (x : Fin N → ℝ) (hx : ∀ i, (⌊x i⌋₊ : ℝ) = x i)
    (l : List (Fin N)) (hl : l.Nodup) :
    Best x l.toFinset 1 (pair (values l x)).1 ∧ Best x l.toFinset 2 (top (values l x)) := by
  induction l with
  | nil =>
    simp only [List.toFinset_nil, values, List.map_nil, top, pair, Nat.zero_add, Nat.cast_zero]
    exact ⟨best_empty x 1, best_empty x 2⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hn : i ∉ l.toFinset := mt List.mem_toFinset.mp hi
    obtain ⟨hu, hv⟩ := ih hl
    rw [List.toFinset_cons, show values (i :: l) x = ⌊x i⌋₊ :: values l x from rfl,
      top_cons, pair, Nat.cast_max, Nat.cast_max, Nat.cast_add, hx i]
    refine ⟨?_, best_insert hn hu hv⟩
    rw [max_comm]
    simpa only [add_zero] using best_insert hn (best_zero x l.toFinset) hu

/-- On any enumeration of the labels, the integer top-two sum realizes exactly
the maximum over subsets of at most two distinct labels for integer offers. -/
theorem topK_eq_top (x : Fin N → ℝ) (hx : ∀ i, (⌊x i⌋₊ : ℝ) = x i)
    (l : List (Fin N)) (hl : l.Nodup) (he : l.toFinset = univ) :
    topK 2 x = (top (values l x) : ℝ) := by
  have ht := (best_pair x hx l hl).2
  rw [he] at ht
  apply le_antisymm
  · apply sup'_le
    intro A _
    split
    · exact ht.2 A (subset_univ _) ‹_›
    · exact Nat.cast_nonneg _
  · obtain ⟨A, _, hc, hv⟩ := ht.1
    exact hv.symm.le.trans (sum_le_topK x hc)

end KUnitProphet.TwoSlotExample.Layer
