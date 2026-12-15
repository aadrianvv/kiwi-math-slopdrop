import KiwiLean.R192.MarkedStableLaplace
import Mathlib.MeasureTheory.Measure.Support

/-!
# R192 §1: directional support is sampled by actual positive jumps

A positive-mass set has a positive stable sum for its indicator mark.
The large Laplace parameter rules out the all-zero event. Applying
this to a countable basis makes the hitting property simultaneous.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KiwiLean.R192.StableCloudSupport

open PositiveStableLaw SigmaFinitePoissonLaplace MarkedStableLaplace CountableLaplaceAssembly

variable {A : Type*} [MeasurableSpace A] [Nonempty A]

/-- A sampled jump has positive size and its direction belongs to the given set. -/
def hits (U : Set A) (η : Cloud (ℝ × A)) : Prop :=
  ∃ n k : ℕ, k < (η n).1 ∧ 0 < mark ((η n).2 k).1 ∧ ((η n).2 k).2 ∈ U

/-- Positive-mass measurable directional targets are hit almost surely.
We use the exact transform of the indicator weighted sum, so no
separate abstract point-process count law is needed here. -/
theorem hits_ae (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ} {U : Set A}
    (hα : 0 < α) (hα₁ : α < 1) (um : MeasurableSet U) (mass : 0 < ν U) :
    ∀ᵐ η ∂markedCloud ν α, hits U η := by
  classical
  let b : A → ℝ := U.indicator (fun _ => 1)
  have bm : Measurable b := measurable_const.indicator um
  have bn (u : A) : 0 ≤ b u := indicator_nonneg (fun _ _ => zero_le_one) u
  have bp (u : A) : b u ^ α = b u := by
    by_cases hu : u ∈ U
    · simp [b, hu]
    · simp [b, hu, Real.zero_rpow hα.ne']
  have bi : Integrable (fun u => b u ^ α) ν := by
    simpa only [bp, b] using (integrable_const (1 : ℝ)).indicator um
  have exponent : (∫ u, b u ^ α ∂ν) = ν.real U := by
    simp only [bp, b]
    exact integral_indicator_one (μ := ν) um
  let X (n : ℕ) (η : Cloud (ℝ × A)) := stratumSum (observable b) n η
  let P := markedCloud ν α
  let bad : Set (Cloud (ℝ × A)) := {η | ∀ n, X n η = 0}
  have badMeas : MeasurableSet bad := by
    have eq : bad = ⋂ n : ℕ, {η | X n η = 0} := by ext η; simp [bad]
    rw [eq]
    exact MeasurableSet.iInter (fun n =>
      (measurable_stratumSum (measurable_observable bm) n) (measurableSet_singleton 0))
  have upper (c : ℝ) (hc : 0 ≤ c) : P.real bad ≤ Real.exp (-(c ^ α * ν.real U)) := by
    rw [← exponent, ← scaled_jump_laplace ν hα hα₁ bm bn bi hc,
      ← integral_indicator_one (μ := P) badMeas]
    have ms : ∀ n, Measurable (fun η => c * X n η) :=
      fun n => (measurable_stratumSum (measurable_observable bm) n).const_mul c
    have ns : ∀ n η, 0 ≤ c * X n η :=
      fun n η => mul_nonneg hc (stratumSum_nonneg (observable_nonneg bn) n η)
    have values (η : Cloud (ℝ × A)) := expNegSum_mem_Icc (fun n => c * X n η) (fun n => ns n η)
    have weightInt : Integrable (fun η => expNegSum (fun n => c * X n η)) P :=
      (integrable_const (1 : ℝ)).mono' (measurable_expNegSum ms ns).aestronglyMeasurable
        (ae_of_all _ fun η => by
          rw [Real.norm_of_nonneg (values η).1]
          exact (values η).2)
    refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator badMeas) weightInt
      (ae_of_all _ fun η => ?_)
    change bad.indicator (fun _ => (1 : ℝ)) η ≤ expNegSum (fun n => c * X n η)
    by_cases h : η ∈ bad
    · have eq : (fun n => c * X n η) = (fun _ : ℕ => (0 : ℝ)) := by
        funext n
        rw [show X n η = 0 from h n, mul_zero]
      simp [h, eq, expNegSum]
    · rw [Set.indicator_of_notMem h]
      exact (values η).1
  have massReal : 0 < ν.real U := ENNReal.toReal_pos (ne_of_gt mass) (measure_ne_top _ _)
  have laplaceZero : Tendsto (fun c : ℝ => Real.exp (-(c ^ α * ν.real U))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop hα).atTop_mul_const massReal)
  have badReal : P.real bad = 0 := le_antisymm
    (ge_of_tendsto laplaceZero ((eventually_ge_atTop 0).mono upper)) measureReal_nonneg
  have badZero : P bad = 0 :=
    ((ENNReal.toReal_eq_zero_iff (P bad)).mp badReal).resolve_right (measure_ne_top _ _)
  have outside : ∀ᵐ η ∂P, η ∉ bad := by
    rw [ae_iff]
    simp only [not_not]
    exact badZero
  filter_upwards [outside] with η yes
  by_contra no
  apply yes
  intro n
  unfold X stratumSum FiniteMarkedPoisson.markedSum
  apply Finset.sum_eq_zero
  intro k hk
  let z := (η n).2 k
  change b z.2 * mark z.1 = 0
  by_cases hu : z.2 ∈ U
  · have h0 : mark z.1 = 0 := le_antisymm
        (le_of_not_gt (fun h => no ⟨n, k, Finset.mem_range.mp hk, h, hu⟩)) (mark_nonneg _)
    rw [h0, mul_zero]
  · simp [b, hu]

variable [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A]

/-- Simultaneously for every open neighborhood of every support point,
there is some positive-size sampled jump in that neighborhood. -/
theorem hits_open_of_support_ae (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∀ᵐ η ∂markedCloud ν α, ∀ U : Set A, IsOpen U → (∃ u ∈ ν.support, u ∈ U) → hits U η := by
  obtain ⟨basis, countable, _, isBasis⟩ := TopologicalSpace.exists_countable_basis A
  let _ : Countable ↑basis := countable.to_subtype
  have allBasis : ∀ᵐ η ∂markedCloud ν α, ∀ V : ↑basis, 0 < ν V.val → hits V.val η := by
    rw [ae_all_iff]
    intro V
    by_cases pos : 0 < ν V.val
    · exact (hits_ae ν hα hα₁ (isBasis.isOpen V.property).measurableSet pos).mono
        (fun _ hit _ => hit)
    · exact ae_of_all _ fun _ h => (pos h).elim
  filter_upwards [allBasis] with η basisHits
  rintro U openU ⟨u, support, hu⟩
  obtain ⟨V, basisV, hv, sub⟩ := isBasis.exists_subset_of_mem_open hu openU
  have positive : 0 < ν V :=
    (Measure.mem_support_iff_forall u).mp support V ((isBasis.isOpen basisV).mem_nhds hv)
  obtain ⟨n, k, hk, size, mem⟩ := basisHits ⟨V, basisV⟩ positive
  exact ⟨n, k, hk, size, sub mem⟩

end KiwiLean.R192.StableCloudSupport
