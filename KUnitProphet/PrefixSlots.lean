module

public import KUnitProphet.Pick

/-!
# Remaining capacity after a prefix

A suffix plays with exactly the slots left by the prefix. Any static
label missing from the selection certifies that the slots were exhausted.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

variable {d : Fin n → ℕ} {m : Fin n → Mark} {G : Guard} {l s t : List (Fin n)}
  {k : ℕ} {i : Fin n}

/-- Every selection is either static or a filler taken at an open guard. -/
theorem pick_type (hi : i ∈ pick G d m l k) :
    m i = .base ∨ (m i = .fill ∧ ∃ r, G (d i) r = true) := by
  induction l generalizing k with
  | nil => simp [pick] at hi
  | cons a l ih =>
    cases k with
    | zero => simp at hi
    | succ k =>
      rw [pick] at hi
      split at hi
      next h =>
        rcases mem_insert.mp hi with rfl | hi
        · cases e : m i with
          | base => exact .inl rfl
          | fill => exact .inr ⟨rfl, k+1, by simpa [e, passes] using h⟩
          | skip => simp [e, passes] at h
        · exact ih hi
      next => exact ih hi

theorem pick_if_room (hl : l.Nodup) (hi : i ∈ l) (hm : m i = .base)
    (h : (pick G d m l k).card < k) : i ∈ pick G d m l k := by
  induction l generalizing k with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    cases k with
    | zero => omega
    | succ k =>
      rw [pick] at h ⊢
      split
      next he =>
        rw [ite_eq_left he, card_insert_of_notMem (fun hu ↦ ha (pick_mem hu))] at h
        exact mem_insert.mpr ((List.mem_cons.mp hi).imp_right fun hi ↦ ih hl hi (by omega))
      next he =>
        rw [ite_eq_right he] at h
        rcases List.mem_cons.mp hi with rfl | hi
        · simp [hm, passes] at he
        · exact ih hl hi h

/-- Concatenate two runs, debiting the actual size of the first selection. -/
theorem pick_append (G : Guard) (d : Fin n → ℕ) (m : Fin n → Mark)
    (hs : s.Nodup) (t : List (Fin n)) (k : ℕ) :
    pick G d m (s ++ t) k =
    pick G d m s k ∪ pick G d m t (k - (pick G d m s k).card) := by
  induction s generalizing k with
  | nil => simp [pick]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hs
    cases k with
    | zero => simp
    | succ k =>
      rw [List.cons_append, pick, pick]
      split
      · rw [ih hl, card_insert_of_notMem (fun hu ↦ hi (pick_mem hu)),
          Nat.succ_sub_succ_eq_sub, insert_union]
      · exact ih hl _

theorem pick_at (G : Guard) (d : Fin n → ℕ) (m : Fin n → Mark)
    (hl : (s ++ i :: t).Nodup) (k : ℕ) :
    let r := k - (pick G d m s k).card
    i ∈ pick G d m (s ++ i :: t) k ↔ 0 < r ∧ passes G (d i) r (m i) = true := by
  obtain ⟨hs, hu, hd⟩ := List.nodup_append.mp hl
  have hi := (List.nodup_cons.mp hu).1
  have hn : i ∉ pick G d m s k := fun h ↦ hd i (pick_mem h) i List.mem_cons_self rfl
  dsimp only
  rw [pick_append _ _ _ hs, mem_union, or_iff_right hn]
  cases k - (pick G d m s k).card with
  | zero => simp
  | succ j =>
    have ht (r) : i ∉ pick G d m t r := fun h ↦ hi (pick_mem h)
    rw [pick]
    cases he : passes G (d i) (j+1) (m i) <;> simp [ht]

/-- A finite nonempty set of labels represented in a list has a last one. -/
theorem last_member {S : Finset (Fin n)} (h : ∃ i ∈ l, i ∈ S) :
    ∃ s i t, l = s ++ i :: t ∧ i ∈ S ∧ ∀ j ∈ t, j ∉ S := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : ∃ i ∈ l, i ∈ S
    · obtain ⟨s, i, t, hl, hi, ht⟩ := ih e
      exact ⟨a :: s, i, t, by simp [hl], hi, ht⟩
    · push Not at e
      obtain ⟨i, hi, hm⟩ := h
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨[], i, l, rfl, hm, e⟩
      · exact (e i hi hm).elim

end KUnitProphet
