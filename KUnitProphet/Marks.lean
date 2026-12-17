module

public import KUnitProphet.Pool
public import KUnitProphet.Sampling

/-!
# Static, optional and ineligible marks

Expand each price atom into three disjoint cases. Only the static
and optional cases can result in a sale. A guard depends on the date
and the number of remaining slots.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

variable {n : ℕ}

/-- Disjoint potential eligibility marks, drawn before processing any label. -/
inductive Mark
  | base
  | fill
  | skip
  deriving DecidableEq

/-- Price paired with its private random mark. -/
abbrev Ticket := ℝ × Mark

/-- A predicate on date and remaining slots for optional offers. -/
abbrev Guard := ℕ → ℕ → Bool

/-- Zero guard retains only the static eligibility test. -/
def closedGuard : Guard := fun _ _ ↦ false

/-- The capacity constraint is imposed separately from the eligibility test. -/
def passes (G : Guard) (b k : ℕ) : Mark → Bool
  | .base => true
  | .fill => G b k
  | .skip => false

namespace Anchor.Pool

variable {I : Instance n} {k : ℕ} {A : Anchor I k} (P : Pool A)

/-- The observable gate uses one coin, summing disjoint mark probabilities
when the guard opens. -/
def guarded (D : Law ℕ) (G : Guard) : Gate :=
  ⟨D, fun b l ↦ if G b l then P.both else cut A.t A.r⟩

/-- Conditional mark law at an observed price. -/
def marks (x : ℝ) : Law Mark where
  support := {.base, .fill, .skip}
  mass := fun m ↦ match m with
    | .base => cut A.t A.r x
    | .fill => P.extra x
    | .skip => 1 - ((cut A.t A.r x : ℝ) + P.extra x)
  nonneg := by
    intro m _
    cases m
    · exact (cut ..).property.1
    · exact (P.extra x).property.1
    · exact sub_nonneg.mpr (P.fit x)
  total := by simp; ring

/-- Price and private mark at one label. -/
def draw (i : Fin n) : Law Ticket where
  support := (I i).support ×ˢ {Mark.base, .fill, .skip}
  mass := fun w ↦ (I i).mass w.1 * (P.marks w.1).mass w.2
  nonneg := fun w hw ↦ mul_nonneg ((I i).nonneg _ (mem_product.mp hw).1)
    ((P.marks w.1).nonneg _ (mem_product.mp hw).2)
  total := by
    rw [sum_product]
    refine Eq.trans ?_ (I i).total
    refine sum_congr rfl fun x _ ↦ ?_
    change ∑ m ∈ (P.marks x).support, (I i).mass x * (P.marks x).mass m = _
    rw [← mul_sum, (P.marks x).total, mul_one]

theorem mean_draw (i : Fin n) (f : Ticket → ℝ) :
    (P.draw i).mean f =
    (I i).toLaw.mean (fun x ↦ (P.marks x).mean (fun m ↦ f (x,m))) := by
  simp only [Law.mean, draw, sum_product, mul_sum, mul_assoc]
  rfl

theorem draw_nn {i : Fin n} {w : Ticket} (hw : w ∈ (P.draw i).support) : 0 ≤ w.1 :=
  (I i).value_nonneg _ (mem_product.mp hw).1

theorem mean_base (i : Fin n) : (P.draw i).mean (fun w ↦ bit (w.2 = .base)) = A.p i := by
  rw [P.mean_draw]
  apply Law.mean_congr
  intro x _
  simp [marks, Law.mean, bit]

theorem mean_fill (i : Fin n) : (P.draw i).mean (fun w ↦ bit (w.2 = .fill)) = P.q i := by
  rw [P.mean_draw]
  apply Law.mean_congr
  intro x _
  simp [marks, Law.mean, bit]

theorem mean_base_price (i : Fin n) :
    (P.draw i).mean (fun w ↦ w.1 * bit (w.2 = .base)) = net I 0 (cut A.t A.r) i := by
  rw [P.mean_draw]
  apply Law.mean_congr
  intro x _
  simp [marks, Law.mean, bit, mul_comm]

theorem mean_fill_price (i : Fin n) :
    (P.draw i).mean (fun w ↦ w.1 * bit (w.2 = .fill)) = net I 0 P.extra i := by
  rw [P.mean_draw]
  apply Law.mean_congr
  intro x _
  simp [marks, Law.mean, bit, mul_comm]

theorem coin_identity (D : Law ℕ) (G : Guard) (b l : ℕ) (x yes no : ℝ) :
    (P.marks x).mean (fun m ↦ if passes G b l m then yes else no) =
      ((P.guarded D G).pass b l x : ℝ) * yes +
      (1 - ((P.guarded D G).pass b l x : ℝ)) * no := by
  cases h : G b l <;> simp [marks, Law.mean, passes, guarded, h, both] <;> ring

end Anchor.Pool
end KUnitProphet
