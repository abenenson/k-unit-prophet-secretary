module

public import KUnitProphet.Optimal
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Agreement on atomic laws

Convert a finite-support probability measure into a prize law, and
conversely. The embedding preserves all policy rewards, the online
value and the expected top-k sum.
-/

@[expose] public noncomputable section

namespace KUnitProphet

namespace General

open Finset MeasureTheory Filter

variable {n k : ℕ}

variable {μ : Measure ℝ} {L : Prize}

/-- The measure is concentrated on the listed atoms, with the specified masses. -/
structure Represents (μ : Measure ℝ) (L : Prize) : Prop where
  almost : ∀ᵐ v ∂μ, v ∈ L.support
  mass : ∀ v ∈ L.support, μ.real {v} = L.mass v

private theorem integral_finite {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    {ν : Measure X} [IsFiniteMeasure ν] {S : Finset X}
    (h : ∀ᵐ x ∂ν, x ∈ S) (f : X → ℝ) :
    ∫ x, f x ∂ν = ∑ x ∈ S, ν.real {x} * f x := by
  have he := setIntegral_finset (μ := ν) (f := f) S IntegrableOn.finset
  rw [Measure.restrict_eq_self_of_ae_mem (s := (S : Set X)) h] at he
  simpa only [smul_eq_mul] using he

theorem Represents.integral [IsFiniteMeasure μ] (h : Represents μ L) (f : ℝ → ℝ) :
    ∫ x, f x ∂μ = L.toLaw.mean f := by
  rw [integral_finite h.almost, Law.mean]
  exact sum_congr rfl fun v hv ↦ by rw [h.mass v hv]

/-- A probability measure supported on any finite list of nonnegative prices
has a representation in the finite game, allowing zero-mass atoms. -/
theorem finite_law [IsProbabilityMeasure μ] (S : Finset ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ S) (hp : ∀ v ∈ S, 0 ≤ v) : ∃ L, Represents μ L := by
  have ht : ∑ v ∈ S, μ.real {v} = 1 := by
    simpa using (integral_finite hs fun _ ↦ 1).symm
  exact ⟨⟨⟨S, fun v ↦ μ.real {v}, fun _ _ ↦ measureReal_nonneg, ht⟩, hp⟩, hs, fun _ _ ↦ rfl⟩

variable {J : KUnitProphet.Instance n} {m : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (m i)]

theorem ae_support (h : ∀ i, Represents (m i) (J i)) :
    ∀ᵐ x ∂Measure.pi m, x ∈ Fintype.piFinset (fun i ↦ (J i).support) := by
  simp only [Fintype.mem_piFinset, ae_all_iff]
  exact fun i ↦ (measurePreserving_eval m i).quasiMeasurePreserving.ae (h i).almost

/-- Independence gives precisely the product weights in the finite expectation. -/
theorem joint_eq (h : ∀ i, Represents (m i) (J i)) (f : (Fin n → ℝ) → ℝ) :
    ∫ x, f x ∂Measure.pi m = joint (fun i ↦ (J i).toLaw) f := by
  rw [integral_finite (ae_support h), joint]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact congrArg (· * f x) (prod_congr rfl fun i _ ↦
    (h i).mass (x i) (Fintype.mem_piFinset.mp hx i))

/-- Borel probability measure corresponding to a single finite prize law. -/
def atomic (L : Prize) : Measure ℝ :=
  ∑ v ∈ L.support, ENNReal.ofReal (L.mass v) • Measure.dirac v

instance atomic_prob (L : Prize) : IsProbabilityMeasure (atomic L) := by
  constructor
  rw [atomic, sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one, ← ENNReal.ofReal_sum_of_nonneg L.nonneg, L.total, ENNReal.ofReal_one]

theorem atomic_represents (L : Prize) : Represents (atomic L) L := by
  constructor
  · rw [ae_iff, atomic, sum_apply]
    refine sum_eq_zero fun v hv ↦ ?_
    simp [Measure.dirac_apply, hv]
  · intro v hv
    rw [measureReal_def, atomic, sum_apply, sum_eq_single_of_mem v hv]
    · simp [ENNReal.toReal_ofReal (L.nonneg v hv)]
    · intro w _ hw
      simp [hw]

/-- Regard a finite-support instance at capacity k as an instance of the general game. -/
def embed (J : KUnitProphet.Instance n) (k : ℕ) : Instance n k where
  law i := atomic (J i)
  prob i := atomic_prob (J i)
  nonneg i := (atomic_represents (J i)).almost.mono fun v hv ↦ (J i).value_nonneg v hv
  finite := by
    let U := Fintype.piFinset (fun i ↦ (J i).support)
    let M := Measure.pi (fun i ↦ atomic (J i))
    have hs : ∀ᵐ x ∂M, x ∈ U :=
      ae_support (m := fun i ↦ atomic (J i)) (J := J) fun i ↦ atomic_represents (J i)
    have hi : IntegrableOn (topK k) (U : Set (Fin n → ℝ)) M := IntegrableOn.finset
    have he := Measure.restrict_eq_self_of_ae_mem (μ := M) (s := (U : Set (Fin n → ℝ))) hs
    rwa [IntegrableOn, he] at hi

variable (J : KUnitProphet.Instance n) (k : ℕ)

theorem mean_embed : mean (embed J k) = means J :=
  funext fun i ↦ funext fun f ↦ (atomic_represents (J i)).integral f

theorem prophet_embed : prophet (embed J k) = KUnitProphet.prophet J k :=
  joint_eq (m := fun i ↦ atomic (J i)) (J := J) (fun i ↦ atomic_represents (J i)) (topK k)

/-- The embedding preserves every policy reward, including arbitrary choices
away from the finite product support. -/
theorem reward_embed (π : Policy n) : reward (embed J k) π = KUnitProphet.reward J k π := by
  rw [reward, mean_embed, reward_eq_eval]

/-- On finite laws the general Bellman value equals the original policy supremum. -/
theorem online_embed : online (embed J k) = KUnitProphet.online J k := by
  rw [online, mean_embed, online_eq_bellman, bellman]

end General
end KUnitProphet
