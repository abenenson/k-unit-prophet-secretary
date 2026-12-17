module

public import KUnitProphet.Direct.Rows

/-!
# Interpreting the rows across entire intervals

A row uses the lower endpoint for the shortage and price correction,
and the upper endpoint for the static suffix probability.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {k : ℕ} {p c : ℝ}

/-- Alternatives for vacancy probability p and the normalized price floor c. -/
def Market (k : ℕ) (p c : ℝ) : Prop :=
  0 ≤ p ∧ ((p ≤ 1 ∧ c = 0.88) ∨
    (p ≤ 1.001 - eta k + 1/Real.sqrt k ∧ c = 0.355))

/-- Data and verified estimates for a finite calendar, with reserve B. -/
structure Scheme (k : ℕ) (p c : ℝ) where
  D : Law ℕ
  B : ℕ → ℕ
  a : ℝ
  T : ℝ
  mass : late D = duration
  bounded : a ∈ Set.Icc (0:ℝ) 1
  nn : 0 ≤ T
  tail : Tail D B k T
  pass : ∀ b ∈ D.support, 0 < b → a * Real.sqrt k ≤ through D b * (eta k * Real.sqrt k) -
      (through D b * k - ↑(k-B b)) * p - intensity * Real.sqrt k
  margin : 0.0001 ≤ intensity * (c * phi a - T - intensity/Real.sqrt k)

theorem single_scheme {L u : ℕ} {y P : ℝ}
    (hk : k ≤ u) (hl : 1 ≤ L) (hlk : L ≤ k) (hy : 0 < y) (hyx : y ≤ Real.sqrt k)
    (he : 0.38 ≤ eta k) (hp : 0 ≤ p) (hp' : p ≤ P)
    (hc : let a := 0.38 - intensity - (↑(L-1):ℝ)*P/y
          0 ≤ a ∧ a ≤ 1 ∧ 0.000102 < intensity *
            (c * phi a - smallTail u L - intensity/y)) : Nonempty (Scheme k p c) := by
  let a := 0.38 - intensity - (↑(L-1):ℝ)*P/y
  have hd := duration_pos
  refine ⟨⟨single, fun _ ↦ L-1, a, smallTail u L, clock_late _ _, ⟨hc.1,hc.2.1⟩,
    by unfold smallTail; positivity, single_tail hk hl, ?_, ?_⟩⟩
  · intro b hm hb
    obtain rfl := single_date hm hb
    rw [single_through, one_mul, one_mul, Nat.cast_sub (show L-1 ≤ k by omega)]
    have ht : 0 ≤ (↑(L-1):ℝ)*P := mul_nonneg (by positivity) (hp.trans hp')
    have hu : (↑(L-1):ℝ)*p ≤ (↑(L-1):ℝ)*P/y * Real.sqrt k :=
      (mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ (↑(L-1):ℝ))).trans
        ((div_mul_cancel₀ _ hy.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left hyx (div_nonneg ht hy.le)))
    unfold a
    linarith only [hu, mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg k)]
  · have hu := div_le_div_of_nonneg_left intensity_pos.le hy hyx
    exact (show (0.0001:ℝ) ≤ 0.000102 by norm_num).trans
      (hc.2.2.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hu _) intensity_pos.le))

theorem row_scheme (b : Row) (h : passes b 102 = true) (hl : b.lo ≤ k) (hu : k ≤ b.hi)
    (he : 0.38 ≤ eta k) (hp : Market k p c) : Nonempty (Scheme k p c) := by
  simp only [passes, decide_eq_true_eq] at h
  obtain ⟨_,_,_,hm,hy,hL,hk,h₀,h₁,ht⟩ := h
  let m := b.root100
  let L := b.gate
  let y := (m:ℝ)/100
  have hym : 0 < y := by unfold y m; positivity
  have hyx : y ≤ Real.sqrt k := by
    have h' : (m:ℝ)*m ≤ 10000*k := by exact_mod_cast hy.trans (Nat.mul_le_mul_left _ hl)
    apply Real.le_sqrt_of_sq_le
    unfold y
    linarith only [h']
  have hM : 0 < (m:ℝ) := by exact_mod_cast hm
  rcases hp with ⟨hn, ⟨hp,rfl⟩ | ⟨hp,rfl⟩⟩
  · have h' := column (u := b.hi) (L := L) (c := 176) hm h₀ (min_le_left _ _) ht
    have hd : (↑(10000000*(L-1)*m):ℝ)/(100000*m*m) = (↑(L-1):ℝ)*1/y := by
      push_cast
      unfold y
      field_simp
      ring
    apply single_scheme hu hL (hk.trans hl) hym hyx he hn hp
    dsimp only at h' ⊢
    rw [← hd]
    simp only [Nat.cast_ofNat, show (176:ℝ)/200 = 0.88 by norm_num] at h'
    exact h'
  · have h' := column (u := b.hi) (L := L) (c := 71) hm h₁ (min_le_right _ _) ht
    have hd : (↑(10000*(L-1)*(621*m+100000)):ℝ)/(100000*m*m) =
        (↑(L-1):ℝ)*(0.621+1/y)/y := by
      push_cast
      unfold y
      field_simp
      ring
    have hp' : p ≤ 0.621+1/y := by linarith only [hp, he, one_div_le_one_div_of_le hym hyx]
    apply single_scheme hu hL (hk.trans hl) hym hyx he hn hp'
    dsimp only at h' ⊢
    rw [← hd]
    simp only [Nat.cast_ofNat, show (71:ℝ)/200 = 0.355 by norm_num] at h'
    exact h'

theorem small_scheme (hk : 2 ≤ k) (hs : k ≤ 255)
    (he : 0.38 ≤ eta k) (hp : Market k p c) : Nonempty (Scheme k p c) :=
  dispatch (fun j ↦ 0.38 ≤ eta j → Market j p c → Nonempty (Scheme j p c))
    (fun b h _ ↦ row_scheme b h) k hk hs he hp

end KUnitProphet.Direct
