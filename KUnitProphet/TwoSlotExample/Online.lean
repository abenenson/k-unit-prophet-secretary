module

public import KUnitProphet.TwoSlotExample.Decision

/-!
# Online value for the labeled lottery

`bellman_perLabel` identifies both stocks in the finite Bellman equation
with the integer recursion. `online_game` normalizes the two-slot optimum.
-/

@[expose] public noncomputable section

namespace KUnitProphet.TwoSlotExample.Layer

open Finset

variable {N : ℕ}

/-- Permutation count times product weight for the remaining offers. -/
def denom (h : ℕ) (l : List Item) := q ^ l.count none * fac h

private theorem factor_erase (h : ℕ) (l : List Item) (p : Item) (hp : p ∈ l) :
    denom h l = factor p * denom h (l.erase p) := by
  unfold denom
  cases p with
  | none =>
    rw [show factor none = q from rfl, (erase_core _).1, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (List.count_pos_iff.mpr hp)]
  | some x =>
    rw [show factor (some x) = 1 from rfl, one_mul, (erase_sure _ _).1]

private theorem erase_tag (F : Fin N → Item) (h : ℕ) (l : List (Fin N))
    (hd : (marks (l.map F)).Nodup) {i : Fin N} (hi : i ∈ l) :
    denom h ((l.map F).erase (F i)) = denom h ((l.erase i).map F) ∧
    perLabel h ((l.map F).erase (F i)) = perLabel h ((l.erase i).map F) := by
  obtain ⟨f, g, _, hl, he⟩ := List.exists_erase_eq hi
  rw [he, hl, List.map_append, List.map_append, List.map_cons]
  cases e : F i with
  | none =>
    obtain ⟨hc, hv⟩ := ordinary_position h (f.map F) (g.map F)
    exact ⟨by unfold denom; rw [hc], hv⟩
  | some x =>
    simp only [hl, List.map_append, List.map_cons, e, marks, List.filterMap_append,
      List.filterMap_cons, id_eq] at hd
    have hx : some x ∉ f.map F := by
      intro hm
      have hx' : x ∈ (f.map F).filterMap id := List.mem_filterMap.mpr ⟨some x, hm, rfl⟩
      exact (List.nodup_append.mp hd).2.2 x hx' x List.mem_cons_self rfl
    rw [sure_position x _ _ hx]
    exact ⟨rfl, rfl⟩

private theorem scaled_average (l : List Item) (h : ℕ) (x : ℝ) :
    (denom (h+1) l : ℝ) * (x / ↑(h+1 : ℕ)) = (denom h l : ℝ) * x := by
  have he : denom (h+1) l = denom h l * (h+1) := by
    unfold denom
    rw [fac, mul_comm (h+1) (fac h), mul_assoc]
  rw [he, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero h))]

private theorem value_zero (I : Instance N) (h : ℕ) (S : Finset (Fin N)) :
    Bellman.value (means I) h S 0 = 0 := by cases h <;> rfl

/-- For any list of distinct labels with distinct sure marks, the optimal real value
at stocks one and two agrees with the scaled per-label recursion. Ordinary tags can repeat. -/
theorem bellman_perLabel (F : Fin N → Item) (h : ℕ) (l : List (Fin N))
    (hl : l.Nodup) (hc : l.length = h) (hd : (marks (l.map F)).Nodup) :
    Matches ((denom h (l.map F) : ℝ) * bellman (prize ∘ F) h l.toFinset 1)
      ((denom h (l.map F) : ℝ) * bellman (prize ∘ F) h l.toFinset 2)
      (perLabel h (l.map F)) := by
  induction h generalizing l with
  | zero => simp [Matches, bellman, Bellman.value, perLabel]
  | succ h ih =>
    unfold bellman
    rw [Bellman.value, Bellman.value,
      List.toFinset_card_of_nodup hl, hc, scaled_average, scaled_average, mul_sum, mul_sum,
      perLabel]
    refine sum_payouts F l hl _ _ (fun p ↦ payout p (denom h ((l.map F).erase p))
      (perLabel h ((l.map F).erase p))) ?_
    intro i hi
    have hs : (l.erase i).toFinset = l.toFinset.erase i := by
      ext j
      rw [List.mem_toFinset, hl.mem_erase_iff, Finset.mem_erase, List.mem_toFinset]
    have hchild := ih (l.erase i) (hl.erase i) (by rw [List.length_erase_of_mem hi, hc]; rfl)
      (hd.sublist ((List.erase_sublist.map F).filterMap id))
    rw [hs] at hchild
    obtain ⟨hm, hv⟩ := erase_tag F h l hd hi
    rw [factor_erase h _ (F i) (List.mem_map_of_mem hi), hm, hv, value_zero]
    exact payout_mean (F i) hchild

theorem fac_eq (j : ℕ) : fac j = j.factorial := by
  induction j with
  | zero => rfl
  | succ j ih => rw [fac, ih, Nat.factorial_succ]

/-- The optimum over all history-dependent policies equals the integer two-slot
entry divided by the number of orders and the product weight of the ordinary offers. -/
theorem online_game (j : ℕ) :
    KUnitProphet.online (game j) 2 = ((perLabel (j+2) (labels j [a,b])).2 : ℝ) /
      ((j+2).factorial * (q : ℝ)^j) := by
  have ht : (labels j [a,b]).count none = j ∧ marks (labels j [a,b]) = [a,b] := by
    simp [labels, marks]
  have e := (bellman_perLabel (tags j) (j+2) (List.ofFn id)
    (List.nodup_ofFn.mpr Function.injective_id) List.length_ofFn
    (by rw [list_tags, ht.2]; decide +kernel)).2
  rw [list_tags, all_labels, denom, ht.1, fac_eq, Nat.cast_mul, Nat.cast_pow,
    mul_comm ((q : ℝ)^j)] at e
  rw [online_eq_bellman, eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero _)) (pow_ne_zero _ q_pos_real.ne')), mul_comm]
  exact e

end KUnitProphet.TwoSlotExample.Layer
