module

public import KUnitProphet.Offline
public import KUnitProphet.Mixture
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite layers of an arbitrary prize law
Each occupied layer of the value axis contributes its width. The same
widths work for the prophet and for every Bellman marginal price.
-/

@[expose] public noncomputable section

namespace KUnitProphet.IID

open Finset

def hit (s x : ℝ) : ℝ := if s ≤ x then 1 else 0

theorem hit_mem (s x) : hit s x ∈ Set.Icc (0:ℝ) 1 := by
  unfold hit
  split <;> simp

def widths (S : Finset ℝ) (w : ℝ → ℝ) : Prop :=
  (∀ s ∈ S, 0 ≤ w s) ∧
  (∀ x ∈ S, ∑ s ∈ S, w s * hit s x = x) ∧
  ∀ x, 0 ≤ x → ∑ s ∈ S, w s * hit s x ≤ x

theorem partition (S : Finset ℝ) (hs : ∀ x ∈ S, 0 ≤ x) : ∃ w, widths S w := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ ↦ 0, by simp [widths]⟩
  | insert a S ha ih =>
    have hn : a ∉ S := fun h ↦ (lt_irrefl _) (ha _ h)
    obtain ⟨w,h0,h1,h2⟩ := ih (fun x h ↦ hs x (mem_insert_of_mem h))
    let u := fun x ↦ if x = a then a - ∑ s ∈ S, w s else w x
    have hu (s) (h : s ∈ S) : u s = w s := ite_eq_right (ha _ h).ne
    have all (x) (hx : a ≤ x) : ∑ s ∈ S, w s * hit s x = ∑ s ∈ S, w s :=
      sum_congr rfl fun s h ↦ by simp [hit, (ha s h).le.trans hx]
    have eq (x) : ∑ s ∈ insert a S, u s * hit s x =
        (a - ∑ s ∈ S, w s) * hit a x + ∑ s ∈ S, w s * hit s x := by
      rw [sum_insert hn, show u a = _ from ite_eq_left rfl]
      exact congrArg (_ + ·) (sum_congr rfl fun i h ↦ by rw [hu i h])
    refine ⟨u, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · have h := h2 x (hs x hx)
        rw [all x le_rfl] at h
        simp [u, h]
      · rw [hu x h]
        exact h0 x h
    · intro x hx
      rw [eq]
      rcases mem_insert.mp hx with rfl|h
      · rw [all x le_rfl]
        simp [hit]
      · rw [show hit a x = 0 from ite_eq_right (ha x h).not_ge, mul_zero, zero_add, h1 x h]
    · intro x hx
      rw [eq]
      rcases le_or_gt a x with h|h
      · rw [all x h]
        simp [hit, h]
      · rw [show hit a x = 0 from ite_eq_right h.not_ge, mul_zero, zero_add]
        exact h2 x hx

variable (P : Prize) {S : Finset ℝ} {w : ℝ → ℝ}

def probAt (s : ℝ) := P.toLaw.mean (hit s)

theorem probAt_mem (s) : probAt P s ∈ Set.Icc (0:ℝ) 1 :=
  P.toLaw.mean_mem fun x _ ↦ hit_mem s x

theorem layer_bound (hS : P.support ⊆ S) (hw : widths S w) (n : ℕ) :
    prophet (fun _ : Fin n ↦ P) 2 ≤
      ∑ s ∈ S, w s * capped 2 (univ : Finset (Fin n)) (fun _ ↦ probAt P s) := by
  let L := fun _ : Fin n ↦ P.toLaw
  let c := fun s (x : Fin n → ℝ) ↦ capped 2 univ (fun i ↦ hit s (x i))
  have eq (s) : joint L (c s) =
      capped 2 (univ : Finset (Fin n)) (fun _ ↦ probAt P s) :=
    joint_count L univ (fun _ ↦ hit s) _
  have e (x : Fin n → ℝ) (hx : ∀ i, x i ∈ (L i).support) :
      topK 2 x ≤ ∑ s ∈ S, w s * c s x := by
    apply sup'_le
    intro T _
    split
    next hc =>
      calc
        _ = ∑ i ∈ T, ∑ s ∈ S, w s * hit s (x i) :=
          sum_congr rfl fun i _ ↦ (hw.2.1 _ (hS (hx i))).symm
        _ ≤ _ := by
          rw [sum_comm]
          refine sum_le_sum fun s hs ↦ ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_le_capped (fun i _ ↦ hit_mem s (x i)) (subset_univ _) hc) (hw.1 _ hs)
    next =>
      exact sum_nonneg fun s hs ↦ mul_nonneg (hw.1 _ hs)
        (capped_nn _ (fun i _ ↦ hit_mem s (x i)))
  refine (joint_mono L e).trans_eq ?_
  simp_rw [joint_sum, joint_mul, eq]

theorem layer_cost (hS : P.support ⊆ S) (hw : widths S w) (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : d ∈ S) :
    ∑ s ∈ S, w s * min a (b * probAt P s) ≤
      a*d + b*P.toLaw.mean (fun x ↦ max (x-d) 0) := by
  let g := fun s x ↦ hit s x * (1-hit s d)
  have h : (∑ s ∈ S, w s * P.toLaw.mean (g s)) ≤
      P.toLaw.mean (fun x ↦ max (x-d) 0) := by
    have he := P.toLaw.mean_sum S (fun s x ↦ w s * g s x)
    simp only [Law.mean_mul] at he
    rw [← he]
    apply Law.mean_mono
    intro x hx
    rcases le_or_gt x d with h|h
    · refine le_trans (b := 0) (sum_nonpos fun s _ ↦ ?_) (le_max_right _ _)
      by_cases ht : s ≤ x
      · simp [g, hit, ht.trans h]
      · simp [g, hit, ht]
    · have hsub (s) : g s x = hit s x - hit s d := by
        by_cases hs : s ≤ d
        · simp [g,hit,hs,hs.trans h.le]
        · simp [g,hit,hs]
      simp_rw [hsub, mul_sub, sum_sub_distrib, hw.2.1 _ (hS hx), hw.2.1 _ hd]
      exact le_max_left _ _
  refine le_trans (b := a*(∑ s ∈ S, w s * hit s d) +
      b*(∑ s ∈ S, w s * P.toLaw.mean (g s))) ?_
    (add_le_add (mul_le_mul_of_nonneg_left ((hw.2.1 d hd).le) ha) (mul_le_mul_of_nonneg_left h hb))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s hs ↦ ?_
  rw [mul_left_comm a, mul_left_comm b, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw.1 _ hs)
  by_cases ht : s ≤ d
  · have hz : g s = fun _ ↦ 0 := by funext x; simp [g,hit,ht]
    rw [hz, Law.mean_const, show hit s d = 1 from ite_eq_left ht, mul_one, mul_zero, add_zero]
    exact min_le_left _ _
  · have hz : g s = hit s := by funext x; simp [g,hit,ht]
    rw [hz, show hit s d = 0 from ite_eq_right ht, mul_zero, zero_add]
    exact min_le_right _ _

end KUnitProphet.IID
