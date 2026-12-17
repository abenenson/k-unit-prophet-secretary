module

public import KUnitProphet.Dates
import Mathlib.Data.List.OfFn

/-!
# Order within date buckets

Stable sorting uses the rank in the original permutation to break all ties.
-/

@[expose] public noncomputable section

namespace KUnitProphet

variable {n : ℕ}

/-- An arrival precedes another when its bucket is earlier, with ties broken by rank. -/
def before (d : Fin n → ℕ) (r : Equiv.Perm (Fin n)) (i j : Fin n) :=
  d i < d j ∨ d i = d j ∧ r i < r j

instance (d : Fin n → ℕ) (r : Equiv.Perm (Fin n)) : DecidableRel (before d r) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ < _ ∨ _ = _ ∧ _ < _))

theorem before_asymm {d : Fin n → ℕ} {r : Equiv.Perm (Fin n)} {i j : Fin n}
    (h : before d r i j) : ¬before d r j i := by
  unfold before at *
  omega

private theorem sort_order (d : Fin n → ℕ) (r : Equiv.Perm (Fin n))
    (l : List (Fin n)) (h : l.Pairwise fun i j ↦ r i < r j) :
    (byDate d l).Pairwise (before d r) := by
  let le (i j : Fin n) := decide (d i ≤ d j)
  have ht (i j k) : le i j → le j k → le i k := by
    simp only [le, decide_eq_true_eq]
    exact le_trans
  have hu (i j) : le i j || le j i := by simpa [le] using le_total (d i) (d j)
  change (l.mergeSort le).Pairwise (before d r)
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    obtain ⟨s, t, he, hf, hs⟩ := List.mergeSort_cons ht hu a l
    have hi := ih hl
    rw [hf, List.pairwise_append] at hi
    have hm := List.pairwise_mergeSort ht hu (a :: l)
    rw [he, List.pairwise_append] at hm
    rw [he, List.pairwise_append, List.pairwise_cons]
    refine ⟨hi.1, ⟨?_, hi.2.1⟩, ?_⟩
    · intro j hj
      have hjl : j ∈ l := List.mem_mergeSort.mp (by rw [hf]; simp [hj])
      have hle := (List.pairwise_cons.mp hm.2.1).1 j hj
      exact (of_decide_eq_true hle).lt_or_eq.imp_right fun he ↦ ⟨he, ha _ hjl⟩
    · intro i hi' j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · left
        simpa [le] using hs i hi'
      · exact hi.2.2 i hi' j hj

/-- Sorting an independent permutation by bucket leaves the original order
inside every bucket. In particular the tie-breaking rank is the inverse permutation. -/
theorem byDate_order (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (byDate d (List.ofFn σ)).Pairwise (before d σ.symm) := by
  apply sort_order
  simp [List.pairwise_ofFn]

/-- Sorting the arrivals does not remove or duplicate any label. -/
theorem byDate_all (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (byDate d (List.ofFn σ)).toFinset = Finset.univ := by
  ext i
  simp [byDate, List.mem_ofFn, σ.surjective i]

end KUnitProphet
