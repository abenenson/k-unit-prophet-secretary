module

public import KUnitProphet.Direct.Pass
public import KUnitProphet.ExchangeLoss
public import KUnitProphet.OrderDate

/-!
# Charging displacement to later static offers

The suffix uses the actual tie order. A factorial correction changes the
denominator from the random number of statics to the fixed capacity.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {n : ℕ}

/-- Actual static arrivals strictly after this label. -/
def followers (d : Fin n → ℕ) (m : Fin n → Mark) (r : Rank n) (i : Fin n) :=
  (bases m).filter (before d r i)

/-- Late candidates followed by at least B + 1 static offers. -/
def danger (B : ℕ → ℕ) (d : Fin n → ℕ) (m : Fin n → Mark) (r : Rank n) :=
  (candidates d m).filter fun i ↦ B (d i) < (followers d m r i).card

variable {d : Fin n → ℕ} {m : Fin n → Mark} {l : List (Fin n)}
  {r : Rank n} {B : ℕ → ℕ} {k : ℕ} {i : Fin n}

/-- Accepted fillers with at most B statics still to arrive in the actual order. -/
def safe (B : ℕ → ℕ) (d : Fin n → ℕ) (m : Fin n → Mark) (r : Rank n) (l : List (Fin n)) (k : ℕ) :=
  (pick (guard B) d m l k \ bases m) \ danger B d m r

private theorem safe_mem (h : i ∈ safe B d m r l k) :
    i ∈ pick (guard B) d m l k ∧ i ∉ bases m ∧
      i ∈ candidates d m ∧ (followers d m r i).card ≤ B (d i) := by
  obtain ⟨hu, hr⟩ := mem_sdiff.mp h
  obtain ⟨hi, hn⟩ := mem_sdiff.mp hu
  have hf := (chosen_kind hi).resolve_left hn
  exact ⟨hi, hn, hf, le_of_not_gt fun he ↦ hr (mem_filter.mpr ⟨hf, he⟩)⟩

/-- If any accepted filler is safe, all safe fillers fit beside the full static set. -/
theorem safe_room (hl : Ordered d l) (ho : l.Pairwise (before d r))
    (hs : (safe B d m r l k).Nonempty) :
    (bases m).card + (safe B d m r l k).card ≤ k := by
  obtain ⟨j, hj⟩ := hs
  obtain ⟨s, i, t, rfl, hi, ht⟩ := last_member ⟨j, hl.all j, hj⟩
  let W := pick (guard B) d m s k
  let U := safe B d m r (s ++ i :: t) k
  let F := followers d m r i
  obtain ⟨hp, _, hc, hr⟩ := safe_mem hi
  have ha := (pick_at _ _ _ hl.nodup _).mp hp
  change 0 < k - W.card ∧ passes (guard B) (d i) (k-W.card) (m i) = true at ha
  rw [(mem_candidates.mp hc).1, passes, guard, protect, decide_eq_true_eq, Nat.cast_lt] at ha
  have hw : W.card < k := Nat.sub_pos_iff_lt.mp ha.1
  have hf : F.card < k-W.card := hr.trans_lt ha.2.2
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
        have h₄ := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 a h₃
        exact mem_union.mpr (.inr (mem_filter.mpr ⟨hb, h₄⟩))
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
late candidates whose strict static suffix exceeds their guard threshold. -/
theorem displacement (B : ℕ → ℕ) (m : Fin n → Mark) (hl : Ordered d l)
    (ho : l.Pairwise (before d r)) (k : ℕ) :
    (pick closedGuard d m l k).card ≤
      (pick (guard B) d m l k ∩ bases m).card + (danger B d m r).card := by
  let W := pick (guard B) d m l k
  let D := bases m
  let F := danger B d m r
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
    · have hr : D.card + ((W \ D) \ F).card ≤ k := safe_room hl ho h
      omega
  · have h : D ⊆ W := fun i hi ↦ pick_if_room hl.nodup (hl.all i) (mem_bases.mp hi) he
    rw [inter_eq_right.mpr h]
    exact hc.trans (Nat.le_add_right ..)


/-- Let D count static offers, G count late candidates and Z count displaced
statics. Clearing denominators in the fraction bound avoids dividing by D
when there are no statics. The correction counts ordered pairs of candidates. -/
theorem ratio (D G k Z : ℕ) (hd : Z ≤ D) (hs : 0 < Z → k ≤ D ∨ k + Z ≤ D + G) :
    k^2 * Z ≤ D * (k*Z + G.descFactorial 2) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_one]
  by_cases hz : Z = 0
  · simp [hz]
  rcases hs (by omega) with h | h
  · nlinarith only [Nat.mul_le_mul_right (k*Z) h, Nat.zero_le (D*((G-1)*G))]
  by_cases he : k ≤ D
  · nlinarith only [Nat.mul_le_mul_right (k*Z) he, Nat.zero_le (D*((G-1)*G))]
  by_cases hg : k < G
  · have ha : k^2 ≤ (G-1)*G := by rw [sq]; exact Nat.mul_le_mul (by omega) hg.le
    nlinarith only [Nat.mul_le_mul hd ha, Nat.zero_le (D*(k*Z))]
  have ha : k*Z ≤ D*G := by
    nlinarith only [Nat.mul_le_mul_right k h, Nat.mul_le_mul (show D ≤ k by omega)
      (show k ≤ k from le_rfl), Nat.zero_le ((k-D)*(k-G)),
      Nat.sub_add_cancel (show D ≤ k by omega), Nat.sub_add_cancel (show G ≤ k by omega)]
  have hb : k ≤ D + (G-1) := by omega
  nlinarith only [Nat.mul_le_mul_right (k*Z) hb, Nat.mul_le_mul_right (G-1) ha]

theorem loss_count (B : ℕ → ℕ) (m : Fin n → Mark) (k : ℕ)
    (hl : Ordered d l) (ho : l.Pairwise (before d r)) :
    (k:ℝ)^2 * (∑ i ∈ bases m, (bit (i ∈ pick closedGuard d m l k) -
      bit (i ∈ pick (guard B) d m l k))) ≤ (bases m).card *
      ((k:ℝ) * (danger B d m r).card + ((candidates d m).card.descFactorial 2:ℝ)) := by
  let W := pick (guard B) d m l k
  let C := pick closedGuard d m l k
  let D := bases m
  let G := candidates d m
  let Z := C.card - (W ∩ D).card
  have hc : C ⊆ D := fun _ h ↦ closed_base h
  have hd : Z ≤ D.card := (Nat.sub_le ..).trans (card_le_card hc)
  have hs (hz : 0 < Z) : k ≤ D.card ∨ k + Z ≤ D.card + G.card := by
    right
    have hw : k ≤ W.card := by
      by_contra! he
      have h : D ⊆ W := fun j hj ↦ pick_if_room hl.nodup (hl.all j) (mem_bases.mp hj) he
      unfold Z at hz
      rw [inter_eq_right.mpr h] at hz
      exact Nat.not_lt_of_ge (card_le_card hc) (Nat.sub_pos_iff_lt.mp hz)
    have hu : W \ D ⊆ G := fun _ h ↦
      (chosen_kind (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
    have h₁ := card_le_card hu
    have h₂ := card_sdiff_add_card_inter W D
    have h₃ := card_le_card hc
    omega
  have he : Z ≤ (danger B d m r).card :=
    Nat.sub_le_iff_le_add'.mpr (displacement B m hl ho k)
  have hr := (ratio D.card G.card k Z hd hs).trans
    (Nat.mul_le_mul_left D.card (Nat.add_le_add_right (Nat.mul_le_mul_left k he) _))
  rw [sum_sub_distrib, sum_bit, sum_bit, filter_mem_eq_inter, filter_mem_eq_inter,
    inter_eq_right.mpr hc, inter_comm]
  have ha : (C.card:ℝ) - (W ∩ D).card ≤ Z := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show C.card ≤ Z + (W ∩ D).card by omega)
  refine (mul_le_mul_of_nonneg_left ha (sq_nonneg (k:ℝ))).trans ?_
  exact_mod_cast hr

end KUnitProphet.Direct
