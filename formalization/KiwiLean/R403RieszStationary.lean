import KiwiLean.R403OrbitGap
import KiwiLean.R403Realization
import KiwiLean.R403ContinuousKoopman
import KiwiLean.R403ContinuousMultiplier
import KiwiLean.R403OperatorKernels
import KiwiLean.R403Bochner
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# R403: stationary comparison from the exponential basis itself

This assembles the physical angle, compact kernel hull, invariant
probability, joint spectral projections and finite orbit restrictions.
Only compactness, convexity and the exponential synthesis isomorphism
are assumed. The ambient almost-everywhere comparison constant is
exactly the physical one.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {K : Set E}

namespace Action.Physical

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a : Action E μ} {k : Kernel E X} {ρ : Measure E}
    [ρ.IsAddHaarMeasure] {γ : ℝ} {M B : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h : a.Physical k (interior K) ρ γ) (hc : IsCompact K) (hK : Convex ℝ K)
    (hb : ∀ y f, ∀ᵐ ω ∂μ, B y f ω = k.k ω y * f ω)
    (ht : HasMoments P a.koopman) (hs : StationaryFormula ρ M B a.koopman)
    (hm : ∀ t, IsStarProjection (M t))

include h hc hK hb ht hs hm in
theorem diagonal (x : Lp ℂ 2 μ) :
    ∀ᵐ t ∂volume, |‖P (cutoff K t) x‖ ^ 2 - ‖M t x‖ ^ 2| ≤ γ * ‖x‖ ^ 2 := by
  obtain ⟨σ, hf, he, ht'⟩ := ht x
  obtain ⟨c, hw⟩ := exists_pulse E
  let W := hw.window K
  filter_upwards [ae_boundary hK volume σ] with t hboundary
  have hp := W.spectral_limit σ hboundary
  rw [he _ (measurable_cutoff K t)] at hp
  have hn := RCLike.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (W.kernel_limit hs t x))
  rw [projection_diagonal (hm t)] at hn
  apply le_of_tendsto (hp.sub hn).abs
  exact Eventually.of_forall fun n ↦ h.pulse_gap hb hs (hw.dilated (radius_pos n)) t x hc σ ht'

include h hc hK hb ht hs hm in
theorem comparison [SeparableSpace (Lp ℂ 2 μ)] (hγ : 0 ≤ γ)
    (hp : ∀ U, MeasurableSet U → IsStarProjection (P U)) :
    ∀ᵐ t ∂volume, ‖P (cutoff K t) - M t‖ ≤ γ := by
  have hh : ∀ᵐ t ∂volume, ∀ i : ℕ,
      |‖P (cutoff K t) (denseSeq (Lp ℂ 2 μ) i)‖ ^ 2 - ‖M t (denseSeq (Lp ℂ 2 μ) i)‖ ^ 2| ≤
        γ * ‖denseSeq (Lp ℂ 2 μ) i‖ ^ 2 :=
    ae_all_iff.mpr fun i ↦ h.diagonal hc hK hb ht hs hm _
  filter_upwards [hh] with t he
  have hP := hp _ (measurable_cutoff K t)
  apply norm_le_of_diagonal (hP.isSelfAdjoint.sub (hm t).isSelfAdjoint) hγ
  intro x
  rw [difference_diagonal hP (hm t)]
  exact (denseRange_denseSeq (Lp ℂ 2 μ)).induction_on
    (p := fun z ↦ |‖P (cutoff K t) z‖ ^ 2 - ‖M t z‖ ^ 2| ≤ γ * ‖z‖ ^ 2) x
    (isClosed_le (by fun_prop) (by fun_prop)) he

end Action.Physical

/-- The stationary input of Part I, including all moment laws and the strict
projection gap, follows from the actual exponential Riesz basis. -/
theorem riesz_stationary (hc : IsCompact K) (hK : Convex ℝ K)
    (h : HasExponentialBasis (volume.restrict (interior K))) : HasStationaryAction K := by
  obtain ⟨q, γ, C, R, hγ, hlt, hC, _, hu, hq⟩ := physical_symbol hc h
  obtain ⟨X, mX, cX, sX, bX, μ, hμ, ρ, hρ, a, k, hk⟩ := hq.action hC.le hu
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hT := a.continuous_koopman hk.continuous_action
  obtain ⟨B, hb, hB, hbs⟩ := k.continuous_multiplier (μ := μ) hk.continuous_kernel hk.support
  obtain ⟨M, hM⟩ := exists_stationary_formula ρ a.norm_koopman hT hB hbs
  have laws := a.kernelLaws k hb hT hB hbs hk.support hk.symmetry hk.convolution
  have hm := hM.projection laws
  obtain ⟨P, hp, ht⟩ := joint_spectral a.koopman_zero_eq a.koopman_add_eq a.norm_koopman hT
  obtain ⟨v, h₁, h₂⟩ := a.koopman_fixed
  refine ⟨X, mX, cX, sX, bX, μ, hμ, ρ, hρ, a, k, B, M, P, γ,
    hk.continuous_action, hk.continuous_kernel, hb, ht.spectral hp, hp, ht,
    ⟨v, norm_ne_zero_iff.mp (by rw [h₁]; exact one_ne_zero),
      atom_of_invariant ht (hp _ (measurableSet_singleton _)) v h₁ h₂⟩,
    hM, hM.continuous, hm, hγ, hlt, hk.comparison hc hK hb ht hM hm hγ hp⟩

#print axioms Action.Physical.comparison
#print axioms riesz_stationary

end KiwiLean.R403.Transfer
