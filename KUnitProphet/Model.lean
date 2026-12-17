module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The finite game

The player knows the laws. A uniformly random permutation, independent of the
offers, determines the order. A policy can use all observations and decisions
so far. A gate uses a finite schedule of dates sampled before the game.
-/

@[expose] public noncomputable section

namespace KUnitProphet

open Finset

/-- A finite probability law. Only masses on the support enter the expectation. -/
structure Law (α : Type) where
  support : Finset α
  mass : α → ℝ
  nonneg : ∀ a ∈ support, 0 ≤ mass a
  total : ∑ a ∈ support, mass a = 1

/-- A finite law of nonnegative offers. -/
structure Prize extends Law ℝ where
  value_nonneg : ∀ x ∈ support, 0 ≤ x

/-- One public law per label. Equal values at different labels are separate offers. -/
abbrev Instance (n : ℕ) := Fin n → Prize

/-- A probability of accepting on a fresh private coin. -/
abbrev Coin := ↥(Set.Icc (0 : ℝ) 1)

/-- Previous labels, prices and acceptance decisions, most recent first. -/
abbrev History (n : ℕ) := List (Fin n × ℝ × Bool)

/-- Inputs are past observations and decisions, slots left, current label and current price. -/
abbrev Policy (n : ℕ) := History n → ℕ → Fin n → ℝ → Coin

variable {n : ℕ}

/-- Expectation for independent coordinates with the indicated finite laws. -/
def joint {α : Type} (L : Fin n → Law α) (f : (Fin n → α) → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun i ↦ (L i).support), (∏ i, (L i).mass (x i)) * f x

/-- Expected payoff over the private coins for fixed values and arrival order.
Only the current observation is passed to the policy along with its state. -/
def play (π : Policy n) (x : Fin n → ℝ) : List (Fin n) → ℕ → History n → ℝ
  | [], _, _ => 0
  | _ :: _, 0, _ => 0
  | i :: rest, k + 1, h =>
    let p : ℝ := π h (k + 1) i (x i)
    p * (x i + play π x rest k ((i, x i, true) :: h)) +
      (1 - p) * play π x rest (k + 1) ((i, x i, false) :: h)

/-- Average payoff under the product law and an independent uniform permutation. -/
def reward (I : Instance n) (k : ℕ) (π : Policy n) : ℝ :=
  joint (fun i ↦ (I i).toLaw) fun x ↦
    (∑ σ : Equiv.Perm (Fin n), play π x (List.ofFn σ) k []) /
      Fintype.card (Equiv.Perm (Fin n))

/-- Supremum over policies with full recall and no information about future observations. -/
def online (I : Instance n) (k : ℕ) : ℝ :=
  sSup (Set.range (reward I k))

/-- Maximum realized sum over subsets of at most `k` distinct labels.
The empty set contributes zero, including when there are no offers. -/
def topK (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  (univ : Finset (Fin n)).powerset.sup' (powerset_nonempty _) fun S ↦
    if S.card ≤ k then ∑ i ∈ S, x i else 0

/-- The offline benchmark takes the expectation after choosing the best subset. -/
def prophet (I : Instance n) (k : ℕ) : ℝ :=
  joint (fun i ↦ (I i).toLaw) (topK k)

/-- A finite law of date buckets and a coin depending on bucket, slots left and value. -/
structure Gate where
  dates : Law ℕ
  pass : ℕ → ℕ → ℝ → Coin

/-- Sort a private sample of dates and use them in arrival order. -/
def Gate.policy (g : Gate) (t : Fin n → ℕ) : Policy n :=
  fun h r _ v ↦ g.pass ((List.ofFn t).mergeSort.getD h.length 0) r v

/-- Draw one independent date per position before play, independently of the permutation. -/
def Gate.reward (g : Gate) (I : Instance n) (k : ℕ) : ℝ :=
  joint (fun _ : Fin n ↦ g.dates) fun t ↦ KUnitProphet.reward I k (g.policy t)

end KUnitProphet
