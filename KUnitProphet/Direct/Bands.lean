module

public import KUnitProphet.Direct.Anchor
public import KUnitProphet.Direct.Large

/-!
# Supply in two narrow bands

Evaluate the prophet envelope on either side of the static threshold.
The high band supplies vetoes and the low band supplies late offers.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {n k : ℕ} {I : Instance n} {A : Anchor I k}

/-- All prices strictly above the veto band. -/
abbrev high (A : Anchor I k) := cut (A.t + 10*A.width) 0

/-- All prices at or above the bottom of the filler band. -/
abbrev low (A : Anchor I k) := cut (A.t - 40*A.width) 1

theorem high_le (h : Narrow A) (x : ℝ) : (high A x : ℝ) ≤ cut A.t A.r x :=
  cut_order (by linarith [h.pos] : A.t < A.t+10*A.width) A.r 0 x

theorem low_ge (h : Narrow A) (x : ℝ) : (cut A.t A.r x : ℝ) ≤ low A x :=
  cut_order (by linarith [h.pos] : A.t-40*A.width < A.t) 1 A.r x

theorem high_overflow (h : Narrow A) :
    overflow k univ (prob I (high A)) ≤ 0.028 * Real.sqrt k := by
  let g (x : ℝ) := max (x-A.t) 0 - 10*A.width*high A x
  have hg (x) : 0 ≤ g x := by
    unfold g high
    rw [cut_zero]
    split
    · change 0 ≤ _ - 10*A.width * 1
      linarith [le_max_left (x-A.t) 0]
    · change 0 ≤ _ - 10*A.width * 0
      simp
  have hx (x : ℝ) : x ≤ A.t + 10*A.width * high A x + 0*high A x + g x := by
    unfold g
    linarith [le_max_left (x-A.t) 0]
  have he := prophet_residual I k A.nonneg (by linarith [h.pos] : 0 ≤ 10*A.width)
    le_rfl (high A) (high A) g hg hx
  have hm (i) : (I i).toLaw.mean g = premium I A.t i - 10*A.width * prob I (high A) i := by
    unfold g
    rw [Law.mean_sub, Law.mean_mul]
    rfl
  simp only [hm, sum_sub_distrib, ← mul_sum] at he
  have hs := h.small
  unfold Anchor.slack Anchor.L envelope at hs
  apply le_of_mul_le_mul_left _ h.pos
  unfold overflow
  linarith only [he, hs]

theorem veto_supply (h : Narrow A) (hc : k*A.t ≤ 0.375*A.L) :
    0.008 * Real.sqrt k ≤ ∑ i, (A.p i - prob I (high A) i) := by
  have hl := capped_mono k (S := univ) (fun i _ ↦ prob_mem I (high A) i)
    (fun i _ ↦ A.mem i) (fun i _ ↦ prob_mono I (high_le h) i)
  have ho := cheap_overflow h hc
  have hu := high_overflow h
  unfold overflow at ho hu
  rw [sum_sub_distrib]
  linarith only [ho,hu,hl]

theorem low_price (hc : 0.375*A.L ≤ k*A.t) : 750*A.width ≤ A.t := by
  have hk := A.pos
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by positivity)
  linarith only [hc,A.width_mul]

theorem filler_supply (h : Narrow A) (hc : 0.375*A.L ≤ k*A.t) :
    0.37 * Real.sqrt k ≤ ∑ i, (prob I (low A) i - A.p i) := by
  have hv : 0 ≤ A.t - 40*A.width := by linarith [low_price hc,h.pos]
  have hx (x : ℝ) : x ≤ A.t-40*A.width + 40*A.width*low A x +
      0*low A x + max (x-A.t) 0 := by
    unfold low
    rw [cut_one, zero_mul, add_zero]
    split
    · change x ≤ A.t-40*A.width + 40*A.width*1 + _
      linarith [le_max_left (x-A.t) 0]
    · change x ≤ A.t-40*A.width + 40*A.width*0 + _
      linarith [le_max_right (x-A.t) 0]
  have he := prophet_components I k hv (by linarith [h.pos] : 0 ≤ 40*A.width)
    le_rfl (low A) (low A) hx
  have hs := h.small
  unfold Anchor.slack Anchor.L envelope at hs
  have hl : (k:ℝ) - capped k univ (prob I (low A)) ≤ 0.007 * Real.sqrt k := by
    apply le_of_mul_le_mul_left _ h.pos
    linarith only [he,hs]
  have hm := overflow_mono k (S := univ) (fun i _ ↦ A.mem i)
    (fun i _ ↦ prob_mem I (low A) i) (fun i _ ↦ prob_mono I (low_ge h) i)
  rw [overflow, overflow, A.cap] at hm
  have hg := mul_le_mul_of_nonneg_right (eta_bound h.two) (Real.sqrt_nonneg k)
  rw [eta, mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hg
  rw [sum_sub_distrib]
  linarith only [hg,hl,hm,Real.sqrt_nonneg k]

theorem fraction {f : Fin n → ℝ} {m : ℝ} (hm : 0 < m) (hu : m ≤ ∑ i, f i) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, ∑ i, r*f i = m := by
  have hs := hm.trans_le hu
  refine ⟨m / ∑ i, f i, ⟨(div_pos hm hs).le, (div_le_one hs).mpr hu⟩, ?_⟩
  rw [← mul_sum, div_mul_cancel₀ _ hs.ne']

theorem filler_pool (h : Narrow A) (hc : 0.375*A.L ≤ k*A.t) :
    ∃ P : A.Pool, (∑ i, P.q i) = 0.37 * Real.sqrt k ∧ Floor P (A.t - 40*A.width) := by
  have hk := A.pos
  obtain ⟨r,hr,hm⟩ := fraction (by positivity) (filler_supply h hc)
  let d (x : ℝ) := (low A x : ℝ) - cut A.t A.r x
  have hd (x) : 0 ≤ d x := sub_nonneg.mpr (low_ge h x)
  have hf (x) : (cut A.t A.r x : ℝ) + r*d x ≤ 1 := by
    have he := mul_le_of_le_one_left (hd x) hr.2
    unfold d at *
    linarith only [he, (low A x).property.2]
  let a (x : ℝ) : Coin := ⟨r*d x, mul_nonneg hr.1 (hd x), by
    linarith only [hf x, (cut A.t A.r x).property.1]⟩
  have ha (x) (hx : x < A.t - 40*A.width) : (a x : ℝ) = 0 := by
    have he : x < A.t := by linarith [h.pos]
    simp [a, d, low, cut_below _ hx, cut_below _ he]
  let P : A.Pool := ⟨a, hf, fun x hx ↦ ha x (by linarith [low_price hc,h.pos])⟩
  refine ⟨P, ?_, ha⟩
  have he (i) : P.q i = r*(prob I (low A) i - A.p i) := by
    change (I i).toLaw.mean (fun x ↦ r*d x) = _
    unfold d
    rw [Law.mean_mul, Law.mean_sub]
    rfl
  exact (sum_congr rfl fun i _ ↦ he i).trans hm

theorem floor_cases (h : Narrow A) (hc : 0.375*A.L ≤ k*A.t)
    (P : A.Pool) (hf : Floor P (A.t-40*A.width)) :
    ∃ c, Market k (free A) c ∧ Floor P (A.L*c/k) := by
  have hk := A.pos
  have hv : free A ∈ Set.Icc (0:ℝ) 1 := vacancy_mem k fun i _ ↦ A.mem i
  rcases le_total (0.1*A.L) (upside A) with hw | hw
  · refine ⟨0.355, ⟨hv.1,.inr ⟨free_upper h hw,rfl⟩⟩, fun x hx ↦ hf x (hx.trans_le ?_)⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [hc,A.width_mul]
  · refine ⟨0.88, ⟨hv.1,.inl ⟨hv.2,rfl⟩⟩, fun x hx ↦ hf x (hx.trans_le ?_)⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [hw,decompose A,A.width_mul]

theorem scheme_exists (hk : 2 ≤ k) {p c : ℝ} (hp : Market k p c) :
    Nonempty (Scheme k p c) := by
  rcases le_or_gt k 255 with h | h
  · exact small_scheme hk h (eta_bound hk) hp
  · exact large_scheme h (eta_large (by omega)) hp

/-- The finite calendar works for every remaining anchor whose threshold
accounts for at least three eighths of its price envelope. -/
theorem reserve_case (h : Narrow A) (hc : 0.375*A.L ≤ k*A.t) : Wins I k := by
  obtain ⟨P,hm,hf⟩ := filler_pool h hc
  obtain ⟨c,hp,hc'⟩ := floor_cases h hc P hf
  obtain ⟨s⟩ := scheme_exists h.two hp
  have ht : late s.D * ∑ i, P.q i = intensity * Real.sqrt k := by
    rw [hm,s.mass]
    norm_num [duration,intensity]
    ring
  have hs : Space P s.D s.B s.a := by
    intro b hb hb'
    rw [ht]
    exact s.pass b hb hb'
  have ha : 0 ≤ phi s.a := by
    unfold phi
    nlinarith [s.bounded.1,s.bounded.2]
  have hu := reserve_payoff P s.D s.tail s.nn ht hc' s.bounded.1 ha hs
  have he := (mul_le_mul_of_nonneg_left s.margin
    (div_nonneg A.L_nn (Real.sqrt_nonneg k))).trans hu
  have hv : gamma k * A.L ≤ A.gate.reward I k := A.lower
  have hx : A.L / Real.sqrt k * 0.0001 = 0.2 * A.width * Real.sqrt k := by
    rw [← margin_scale]
    norm_num
    ring
  rw [hx] at he
  apply enough_gain A (P.guarded s.D (guard s.B))
  linarith only [he,hv]

end KUnitProphet.Direct
