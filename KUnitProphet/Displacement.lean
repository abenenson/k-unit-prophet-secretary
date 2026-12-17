module

public import KUnitProphet.GuardPath

/-!
# Displaced static offers have a one-date certificate

Among accepted fillers without a certificate, consider the last one.
Its guard leaves room for every static offer still to come.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

variable {d : Fin n → ℕ} {m : Fin n → Mark} {l : List (Fin n)}
  {B : ℕ → ℝ} {k : ℕ} {i : Fin n}

/-- Fillers accepted without a one-date certificate. -/
def safe (B : ℕ → ℝ) (d : Fin n → ℕ) (m : Fin n → Mark) (l : List (Fin n)) (k : ℕ) :=
  (pick (protect B) d m l k \ bases m) \ risky B d m

private theorem safe_mem (h : i ∈ safe B d m l k) :
    i ∈ pick (protect B) d m l k ∧ i ∉ bases m ∧
      i ∈ candidates d m ∧ (↑(suffix d m (d i)).card : ℝ) ≤ B (d i) := by
  obtain ⟨hu, hr⟩ := mem_sdiff.mp h
  obtain ⟨hi, hn⟩ := mem_sdiff.mp hu
  have hf := (chosen_kind hi).resolve_left hn
  exact ⟨hi, hn, hf, le_of_not_gt fun he ↦ hr (mem_filter.mpr ⟨hf, he⟩)⟩

theorem safe_room (hl : Ordered d l) (hs : (safe B d m l k).Nonempty) :
    (bases m).card + (safe B d m l k).card ≤ k := by
  obtain ⟨j, hj⟩ := hs
  obtain ⟨s, i, t, rfl, hi, ht⟩ := last_member ⟨j, hl.all j, hj⟩
  let W := pick (protect B) d m s k
  let U := safe B d m (s ++ i :: t) k
  let F := suffix d m (d i)
  obtain ⟨hp, _, hc, hr⟩ := safe_mem hi
  have ha := (pick_at _ _ _ hl.nodup _).mp hp
  change 0 < k - W.card ∧ passes (protect B) (d i) (k-W.card) (m i) = true at ha
  rw [(mem_candidates.mp hc).1, passes, protect, decide_eq_true_eq] at ha
  have hw : W.card < k := Nat.sub_pos_iff_lt.mp ha.1
  have hf : F.card < k-W.card := Nat.cast_lt.mp (hr.trans_lt ha.2.2)
  obtain ⟨hs, hn, hd⟩ := List.nodup_append.mp hl.nodup
  have hu : bases m ∪ U ⊆ insert i (W ∪ F) := by
    intro a h
    by_cases he : a = i
    · exact mem_insert.mpr (.inl he)
    apply mem_insert_of_mem
    rcases mem_union.mp h with hb | hb
    · rcases List.mem_append.mp (hl.all a) with h₁ | h₂
      · exact mem_union.mpr (.inl (pick_if_room hs h₁ (mem_bases.mp hb) hw))
      · have h₃ := (List.mem_cons.mp h₂).resolve_left he
        have h₄ := (List.pairwise_cons.mp (List.pairwise_append.mp hl.sorted).2.1).1 a h₃
        exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, mem_bases.mp hb, h₄⟩))
    · have hp' := (safe_mem hb).1
      rw [pick_append _ _ _ hs] at hp'
      rcases mem_union.mp hp' with h₁ | h₂
      · exact mem_union.mpr (.inl h₁)
      · exact (ht a ((List.mem_cons.mp (pick_mem h₂)).resolve_left he) hb).elim
  have hd' : Disjoint (bases m) U :=
    disjoint_right.mpr fun _ h ↦ (safe_mem h).2.1
  have he := card_le_card hu
  rw [card_union_of_disjoint hd'] at he
  have hc' := card_insert_le i (W ∪ F)
  have hf' := card_union_le W F
  change (bases m).card + U.card ≤ k
  omega

/-- The number of displaced static selections is bounded by the number of
late candidates whose inclusive static suffix exceeds their guard threshold. -/
theorem displacement (B : ℕ → ℝ) (m : Fin n → Mark) (hl : Ordered d l) (k : ℕ) :
    (pick closedGuard d m l k).card ≤
      (pick (protect B) d m l k ∩ bases m).card + (risky B d m).card := by
  let W := pick (protect B) d m l k
  let D := bases m
  let F := risky B d m
  have hc : (pick closedGuard d m l k).card ≤ D.card := card_le_card fun _ h ↦ closed_base h
  have hw : W.card ≤ k := pick_card ..
  change _ ≤ (W ∩ D).card + F.card
  rcases hw.eq_or_lt with he | he
  · have h₁ := card_sdiff_add_card_inter W D
    have h₂ := card_sdiff_add_card_inter (W \ D) F
    have h₃ := card_le_card (inter_subset_right (s₁ := W \ D) (s₂ := F))
    rcases ((W \ D) \ F).eq_empty_or_nonempty with h | h
    · have hk := pick_card closedGuard d m l k
      rw [h, card_empty] at h₂
      omega
    · have hr : D.card + ((W \ D) \ F).card ≤ k := safe_room hl h
      omega
  · have h : D ⊆ W := fun i hi ↦ pick_if_room hl.nodup (hl.all i) (mem_bases.mp hi) he
    rw [inter_eq_right.mpr h]
    exact hc.trans (Nat.le_add_right ..)

/-- If fewer than half the slots are statically claimed, even one lost static
offer requires at least half a capacity of optional candidates. -/
theorem rare_displacement (B : ℕ → ℝ) (hl : Ordered d l) (hi : i ∈ bases m)
    (hs : 2*(bases m).card < k) (hm : i ∉ pick (protect B) d m l k) :
    k ≤ 2*(candidates d m).card := by
  have he : k ≤ (pick (protect B) d m l k).card :=
    le_of_not_gt fun h ↦ hm (pick_if_room hl.nodup (hl.all i) (mem_bases.mp hi) h)
  have hw : pick (protect B) d m l k ⊆ bases m ∪ candidates d m :=
    fun _ h ↦ mem_union.mpr (chosen_kind h)
  have hc := he.trans ((card_le_card hw).trans (card_union_le ..))
  omega

end KUnitProphet
