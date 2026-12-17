module

public import KUnitProphet.IID.Benchmark
public import KUnitProphet.IID.Certificate
public import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # From the integer tests to all layers and horizons -/

@[expose] public noncomputable section

namespace KUnitProphet.IID

abbrev Mixer := (ℕ → ℝ) →ₗ[ℝ] ℝ
def ask (a : ℕ) (i : ℕ) := min (a : ℝ) (125*i)
def result (n i : ℕ) : ℝ := score n i
def Supported (n : ℕ) (z b : ℝ) : Prop :=
  ∃ L : Mixer, Monotone L ∧ (∀ a, L (ask a) ≤ min (a:ℝ) (1000*z)) ∧
    5*unit*b ≤ 6*L (result n)

private def line (k : ℕ) (y z : ℝ) :=
  cap k y + (z-((k:ℝ)+2)*y)*slope k y

set_option maxHeartbeats 1200000 in
private theorem at_end (k i t : ℕ) (ht : t ≤ 16*(k+2))
    (h : test (k+2) i t = true) :
    5*unit*line k (t / (16*((k:ℝ)+2))) (i/8) ≤ 6*result (k+2) i := by
  unfold test at h
  simp only [Nat.add_sub_cancel, decide_eq_true_eq] at h
  replace h := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast [Nat.cast_sub ht] at h
  let d : ℝ := 16*((k:ℝ)+2)
  have hd : 0 < d := by unfold d; positivity
  change 5*(unit:ℝ)*line k (t/d) (i/8) ≤ 6*(score (k+2) i:ℝ)
  unfold line cap slope
  rw [show 1-(t:ℝ)/d = (d-t)/d by field_simp, pow_succ, div_pow]
  rw [pow_add] at h
  change 5*(unit:ℝ)*(2*(d^k*d^2)+2*i*((k:ℝ)+2)*(d+k*t)*(d-t)^k) ≤
    6*(score (k+2) i:ℝ)*(d^k*d^2)+5*(unit:ℝ)*(2*d*d+2*k*t*d+(k+1)*k*t*t)*(d-t)^k at h
  field_simp
  unfold d at *
  linarith only [h]

private theorem cell (k i t : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (lo : i ≤ 8*(((k:ℝ)+2)*p)) (hi : 8*(((k:ℝ)+2)*p) ≤ i+1)
    (ht : t ≤ 16*(k+2)) (ha : test (k+2) i t = true)
    (hb : test (k+2) (i+1) t = true) :
    Supported (k+2) (((k:ℝ)+2)*p) (cap k p) := by
  let r := 8*(((k:ℝ)+2)*p)-i
  have hr : 0 ≤ r := sub_nonneg.mpr lo
  have hs : 0 ≤ 1-r := by unfold r; linarith
  let L : Mixer := (1-r) • LinearMap.proj i + r • LinearMap.proj (i+1)
  have ev (g : ℕ → ℝ) : L g = (1-r)*g i+r*g (i+1) := rfl
  refine ⟨L, ?_, ?_, ?_⟩
  · intro f g h
    rw [ev, ev]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) hs) (mul_le_mul_of_nonneg_left (h _) hr)
  · intro a
    rw [ev]
    refine le_min ?_ ?_
    · have e (j) : ask a j ≤ (a:ℝ) := min_le_left _ _
      linarith only [mul_le_mul_of_nonneg_left (e i) hs, mul_le_mul_of_nonneg_left (e (i+1)) hr]
    · have e (j : ℕ) : ask a j ≤ (125:ℝ)*j := min_le_right _ _
      have h := add_le_add (mul_le_mul_of_nonneg_left (e i) hs)
        (mul_le_mul_of_nonneg_left (e (i+1)) hr)
      push_cast at h
      unfold r at *
      linarith only [h]
  · let y := (t:ℝ)/(16*((k:ℝ)+2))
    have hy : y ∈ Set.Icc (0:ℝ) 1 := by
      refine ⟨by unfold y; positivity, (div_le_one (by positivity)).mpr ?_⟩
      exact_mod_cast ht
    have e : cap k p ≤ line k y (((k:ℝ)+2)*p) := by
      unfold line
      linarith only [tangent k hp hy]
    have he : line k y (((k:ℝ)+2)*p) =
        (1-r)*line k y (i/8)+r*line k y (((i+1:ℕ):ℝ)/8) := by
      unfold line r
      push_cast
      ring
    rw [ev]
    refine (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 5*unit)).trans ?_
    rw [he]
    unfold y
    linarith only [mul_le_mul_of_nonneg_left (at_end k i t ht ha) hs,
      mul_le_mul_of_nonneg_left (at_end k (i+1) t ht hb) hr]

private theorem cell_range (k m : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hm : m ≤ 8*(k+2)) (h : cells (k+2) m = true)
    (hi : 8*(((k:ℝ)+2)*p) < m) :
    Supported (k+2) (((k:ℝ)+2)*p) (cap k p) := by
  induction m with
  | zero =>
    have h0 := hp.1
    exact False.elim ((not_lt_of_ge (by push_cast; positivity)) hi)
  | succ m ih =>
    rw [cells, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases lt_or_ge (8*(((k:ℝ)+2)*p)) m with hl|hl
    · exact ih (by omega) h.2 hl
    · apply cell k m _ p hp hl (by push_cast at hi; exact hi.le) _ h.1.1 h.1.2
      split <;> omega

private theorem tail (n m : ℕ) (z b : ℝ) (hz : (m:ℝ) ≤ 8*z) (hb : b ≤ 2)
    (h : 10*unit ≤ 6*score n m) : Supported n z b := by
  refine ⟨LinearMap.proj m, fun _ _ h ↦ h m, fun a ↦ le_min (min_le_left _ _) ?_, ?_⟩
  · exact (min_le_right _ _).trans (by linarith)
  · change 5*(unit:ℝ)*b ≤ 6*(score n m:ℝ)
    have h' : 10*(unit:ℝ) ≤ 6*(score n m:ℝ) := by exact_mod_cast h
    linarith only [h', mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) unit)]

private theorem cap_le (k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) : cap k p ≤ 2 := by
  have hp0 := hp.1
  have hp1 := sub_nonneg.mpr hp.2
  exact sub_le_self _ (by positivity)

theorem all_layers (checks : ∀ n, 2 ≤ n → n ≤ 150 → check n = true)
    (k : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Supported (min (k+2) 150) (((k:ℝ)+2)*p) (cap k p) := by
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    by_cases hn : k+2 ≤ 150
    · rw [min_eq_left hn]
      have h := checks (k+2) (by omega) hn
      unfold check at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases lt_or_ge (8*(((k:ℝ)+2)*p)) (min 80 (8*(k+2)) : ℕ) with hz|hz
      · exact cell_range _ _ _ hp (min_le_right _ _) h.1 hz
      · exact tail _ _ _ _ hz (cap_le k hp) h.2
    · cases k with
      | zero => omega
      | succ k =>
        rw [min_eq_right (by omega)]
        push_cast
        rcases le_or_gt 10 ((((k:ℝ)+1)+2)*p) with hz|hz
        · have h := checks 150 (by decide) le_rfl
          unfold check at h
          rw [Bool.and_eq_true, decide_eq_true_eq] at h
          refine tail 150 _ _ _ ?_ (cap_le _ hp) h.2
          norm_num
          linarith only [hz]
        · let q := (((k:ℝ)+1)+2)*p/(k+2)
          have hq : q ∈ Set.Icc (0:ℝ) 1 := by
            have hp0 := hp.1
            have hk : (148:ℝ) ≤ k := by exact_mod_cast (show 148 ≤ k by omega)
            exact ⟨by unfold q; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
          have he : ((k:ℝ)+2)*q = (((k:ℝ)+1)+2)*p :=
            mul_div_cancel₀ _ (by positivity)
          have hs := spread k hq hp.1 (by linarith)
          have h := ih k (by omega) q hq
          rw [min_eq_right (by omega : 150 ≤ k+2), he] at h
          obtain ⟨L,hL,ha,hb⟩ := h
          exact ⟨L,hL,ha,(mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 5*unit)).trans hb⟩

end KUnitProphet.IID
