module

public import KUnitProphet.Direct.Small
public import KUnitProphet.Direct.Tilt

/-!
# The moving reserve from 256 slots onward

Use k equal late buckets. The guard includes the current bucket in its
suffix, and the pass estimate pays for that overlap exactly once.
-/

@[expose] public noncomputable section

namespace KUnitProphet.Direct

open Finset

variable {k : ℕ} {p c : ℝ}

/-- Integer reserve at the left endpoint of a late bucket, including a safety margin. -/
def moving (k : ℕ) (D : Law ℕ) (b : ℕ) := ⌊width D b*k + 0.32*Real.sqrt k⌋₊

theorem root_large (hk : 256 ≤ k) : 16 ≤ Real.sqrt k :=
  Real.le_sqrt_of_sq_le ((by norm_num : (16:ℝ)^2 ≤ 256).trans (by exact_mod_cast hk))

theorem large_tail (hk : 256 ≤ k) (hk' : 0 < k) :
    Tail (clock k hk') (moving k (clock k hk')) k 0.0104 := by
  intro n i f hf hm b _ hb
  let D := clock k hk'
  let w := width D b
  have hw : w ∈ Set.Icc (0:ℝ) duration := width_mem hk' hb
  rw [← uniform_const (α := Rank n) (0.0104:ℝ)]
  refine uniform_le fun r ↦ ?_
  let q (l : Fin n) := follow D b r i l * f l
  have ht (l : Fin n) : follow D b r i l ∈ Set.Icc (0:ℝ) 1 :=
    D.mean_mem fun _ _ ↦ ⟨bit_nn _, bit_le_one _⟩
  have hq (l : Fin n) (_ : l ∈ univ.erase i) : q l ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (ht l).1 (hf l).1,
      (mul_le_of_le_one_left (hf l).1 (ht l).2).trans (hf l).2⟩
  have hu : (∑ l ∈ univ.erase i, q l) ≤ w*((k:ℝ)+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hw.1)
    rw [mul_sum]
    refine sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_ (hf l).1
    exact D.mean_mono fun _ _ ↦ bit_le fun h ↦ h.elim LT.lt.le (fun he ↦ he.1.le)
  refine (chernoff hq (show 0 ≤ 24 / Real.sqrt k by positivity)
    (t := w*k + 0.32*Real.sqrt k) rfl).trans ((Real.exp_le_exp.mpr ?_).trans exp_cut)
  have he := tilt_bound (μ := ∑ l ∈ univ.erase i, q l) (root_large hk) hw.1 hw.2
    (by simpa only [Real.sq_sqrt (Nat.cast_nonneg k)] using hu)
  rwa [Real.sq_sqrt (Nat.cast_nonneg k)] at he

theorem moving_gap (hk : 256 ≤ k) (hk' : 0 < k) (b : ℕ)
    (hm : b ∈ (clock k hk').support) (hb : 0 < b) :
    let D := clock k hk'
    0.994 ≤ through D b ∧
      through D b * k - ↑(k-moving k D b) ≤ 0.321*Real.sqrt k := by
  have hx := root_large hk
  have hw := width_mem hk' hb
  let D := clock k hk'
  have hf : (moving k D b:ℝ) ≤ width D b*k + 0.32*Real.sqrt k :=
    Nat.floor_le (add_nonneg (mul_nonneg hw.1 (by positivity)) (by positivity))
  have hd := mul_le_mul_of_nonneg_right hw.2 (Nat.cast_nonneg (α := ℝ) k)
  have he : moving k D b ≤ k := by
    have hx' := mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg k)
    norm_num [duration] at hd
    exact Nat.cast_le (α := ℝ) |>.mp (by
      linarith only [hf, hd, hx', Real.sq_sqrt (Nat.cast_nonneg k), Real.sqrt_nonneg k])
  dsimp only
  rw [clock_through hk' hm hb, Nat.cast_sub he]
  have ht : duration / (k:ℝ) * k = duration := div_mul_cancel₀ _ (by positivity)
  have hu := hw.2
  have hn := div_nonneg duration_pos.le (Nat.cast_nonneg (α := ℝ) k)
  norm_num [duration] at hu hn ht ⊢
  constructor
  · linarith only [hu, hn]
  · linarith only [ht, hx, hf]

theorem large_pass (hk : 256 ≤ k) (hk' : 0 < k) (he : 0.395 ≤ eta k)
    {a P : ℝ} (hp : 0 ≤ p) (hu : p ≤ P)
    (ha : a ≤ 0.994*0.395 - 0.321*P - intensity)
    (b : ℕ) (hm : b ∈ (clock k hk').support) (hb : 0 < b) :
    let D := clock k hk'
    a * Real.sqrt k ≤ through D b * (eta k * Real.sqrt k) -
      (through D b * k - ↑(k-moving k D b)) * p - intensity * Real.sqrt k := by
  obtain ⟨ht,hd⟩ := moving_gap hk hk' b hm hb
  have hx := Real.sqrt_nonneg k
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul ht he (by norm_num) (by linarith)) hx
  have h₂ := mul_le_mul_of_nonneg_right hd hp
  have h₃ := mul_le_mul_of_nonneg_right hu hx
  dsimp only
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right ha hx]

theorem large_margin {v : ℝ} (hx : 16 ≤ Real.sqrt k) (hv : 0.056 ≤ v) :
    0.0001 ≤ intensity * (v - 0.0104 - intensity/Real.sqrt k) := by
  have he := div_le_div_of_nonneg_left intensity_pos.le (by norm_num) hx
  have hd : 0.000100923975 = intensity * (0.056 - 0.0104 - intensity/16) := by
    norm_num [intensity]
  refine (show (0.0001:ℝ) ≤ 0.000100923975 by norm_num).trans ?_
  rw [hd]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub hv le_rfl) he) intensity_pos.le

theorem large_scheme (hk : 256 ≤ k) (he : 0.395 ≤ eta k)
    (hp : Market k p c) : Nonempty (Scheme k p c) := by
  have hk' : 0 < k := by omega
  have hx := root_large hk
  let D := clock k hk'
  rcases hp with ⟨hn, ⟨hp,rfl⟩ | ⟨hp,rfl⟩⟩
  · exact ⟨⟨D, moving k D, 0.06941, 0.0104, clock_late _ _, by norm_num, by norm_num,
      large_tail hk hk', large_pass hk hk' he hn hp (by norm_num [intensity]),
      large_margin hx (by norm_num [phi])⟩⟩
  · have hu : p ≤ 0.67 := by
      linarith only [hp, he, one_div_le_one_div_of_le (by norm_num) hx]
    exact ⟨⟨D, moving k D, 0.17534, 0.0104, clock_late _ _, by norm_num, by norm_num,
      large_tail hk hk', large_pass hk hk' he hn hu (by norm_num [intensity]),
      large_margin hx (by norm_num [phi])⟩⟩

end KUnitProphet.Direct
