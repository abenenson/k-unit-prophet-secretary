module

public import KUnitProphet.TwoSlotExample.Subset
public import KUnitProphet.TwoSlotExample.Offers
public import KUnitProphet.TagCounts

/-!
# Expected top-two value of the labeled lottery

`joint_draw` integrates an arbitrary statistic of distinct ordinary labels.
`prophet_game` adds both point masses and normalizes the offline numerator.
-/

@[expose] public noncomputable section

namespace KUnitProphet.TwoSlotExample.Layer

open Finset

variable {N : ℕ}

private theorem values_cons (l : List (Fin N)) (x : Fin N → ℝ) {i : Fin N} (hi : i ∉ l)
    (u : ℕ) : values (i :: l) (Function.update x i u) = u :: values l x := by
  rw [values, List.map_cons, Function.update_self, Nat.floor_natCast]
  congr 1
  exact List.map_congr_left fun j hj ↦ by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

/-- For distinct ordinary labels, the independent product expectation of any
integer statistic is the weighted list sum divided by one factor of `q` per label. -/
theorem joint_draw (I : Instance N) (l : List (Fin N)) (hl : l.Nodup)
    (ho : ∀ i ∈ l, I i = ordinary) (f : List ℕ → ℕ) :
    ((q ^ l.length : ℕ) : ℝ) * joint (fun i ↦ (I i).toLaw) (fun x ↦ (f (values l x) : ℝ)) =
      (draw law l.length f : ℝ) := by
  induction l generalizing f with
  | nil => simp [values, joint_const, draw]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [List.length_cons, pow_succ', draw, joint_condition _ i]
    rw [ho i List.mem_cons_self]
    apply ordinary_mean
    intro u
    simp only [values_cons _ _ hi]
    exact ih hl (fun j hj ↦ ho j (List.mem_cons_of_mem i hj)) (fun xs ↦ f (u :: xs))

private theorem integer_support (p : Item) {v : ℝ} (hv : v ∈ (prize p).support) :
    (⌊v⌋₊ : ℝ) = v := by
  cases p with
  | none =>
    change v ∈ prices at hv
    obtain ⟨w, _, rfl⟩ := mem_image.mp hv
    rw [Nat.floor_natCast]
  | some x =>
    rw [show v = (x : ℝ) from mem_singleton.mp hv, Nat.floor_natCast]

private theorem arrange (j : ℕ) :
    ∃ (u v : Fin (j+2)) (l : List (Fin (j+2))), tags j u = some a ∧ tags j v = some b ∧
      l.length = j ∧ (∀ i ∈ l, game j i = ordinary) ∧ (u :: v :: l).Nodup ∧
      (u :: v :: l).toFinset = univ := by
  have ht := list_tags j
  unfold labels at ht
  obtain ⟨l, t, he, hl, hs⟩ := List.map_eq_append_iff.mp ht
  simp only [List.map_cons, List.map_nil] at hs
  obtain ⟨u, t', rfl, hu, ht'⟩ := List.map_eq_cons_iff.mp hs
  obtain ⟨v, t'', rfl, hv, ht''⟩ := List.map_eq_cons_iff.mp ht'
  obtain rfl : t'' = [] := List.map_eq_nil_iff.mp ht''
  have hc : l.length = j := by simpa using congrArg List.length hl
  have hp : (u :: v :: l).Perm (List.ofFn id) := by
    rw [he]
    exact List.perm_append_comm (l₁ := [u,v]) (l₂ := l)
  refine ⟨u, v, l, hu, hv, hc, ?_, hp.nodup_iff.mpr
    (List.nodup_ofFn.mpr Function.injective_id), ?_⟩
  · intro i hi
    have ho : tags j i = none := List.map_eq_replicate_iff.mp (by rw [hc, hl]) i hi
    rw [game, ho]
    rfl
  · rw [← all_labels]
    ext i
    exact List.mem_toFinset.trans (hp.mem_iff.trans List.mem_toFinset.symm)

/-- Exact offline value. Integrate the two largest marks over the product of
`j` ordinary prizes and the point masses at 42 and 59. -/
theorem prophet_game (j : ℕ) :
    KUnitProphet.prophet (game j) 2 =
      (draw law j (fun ys ↦ top (a :: b :: ys)) : ℝ) / (q : ℝ)^j := by
  obtain ⟨u, v, l, hu, hv, hc, ho, hd, he⟩ := arrange j
  have h := joint_draw (game j) l (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
    ho (fun ys ↦ top (a :: b :: ys))
  rw [hc, Nat.cast_pow] at h
  rw [eq_div_iff (pow_ne_zero _ q_pos_real.ne'), mul_comm, ← h]
  congr 1
  apply joint_congr
  intro x hx
  rw [topK_eq_top x (fun i ↦ integer_support _ (hx i)) _ hd he]
  have hval (i : Fin (j+2)) (c : ℕ) (hi : tags j i = some c) : x i = c := by
    have hm : x i ∈ (prize (tags j i)).support := hx i
    rw [hi] at hm
    exact mem_singleton.mp hm
  simp only [values, List.map_cons, hval u a hu, hval v b hv, Nat.floor_natCast]

end KUnitProphet.TwoSlotExample.Layer
