import KiwiLean.R007.FiniteEndpointLaw
import KiwiLean.P4a.PerronAsymptotic
import KiwiLean.P4a.ShiftKilling
import KiwiLean.P4a.WindowGrid
import KiwiLean.R007.EndpointRectanglePair
/-! Genuine probabilities for continuous monitoring and positive-measure
endpoint rectangles, with a strictly positive leading constant, from the
actual causal Gaussian state rather than a postulated gap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace Topology

theorem chosen_perron_rectangles {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} :
    let Z := state J hidden
    let ν := (noise (Fin 2)).restrict (negative readout)
    ∀ {T : ℝ → Perron.Op ν} {K : ℝ → State × State → ℝ} {θ δ C : ℝ} {f g : Perron.V ν},
      Perron.Asymptotic T θ δ C f g →
      (∀ t>0,KernelAction ν (K t) (T t)) →
      (∀ t>0,(P.restrict (window Z readout (grid t) 0)).map (fun w => (Z 0 w,Z t w)) =
        (ν.prod ν).withDensity (fun p => ENNReal.ofReal (K t p))) →
      ∀ {A B : Set State}, MeasurableSet A → MeasurableSet B → 0 < ν A → 0 < ν B →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => exp (θ*t) *
        (P.restrict (window Z readout (grid t) 0)).real (((Z 0) ⁻¹' A) ∩ ((Z t) ⁻¹' B))) atTop (𝓝 c) := by
  intro Z ν T K θ δ C f g h hk hl
  intro A B ma mb ha hb
  let a := endpointIndicator ν ma
  let b := endpointIndicator ν mb
  have hfa : 0 < ⟪a,f⟫ := by
    rw [real_inner_comm]; exact endpointIndicator_pos ma ha h.f_pos
  have hgb : 0 < ⟪g,b⟫ := endpointIndicator_pos mb hb h.g_pos
  refine ⟨⟪g,b⟫ * ⟪a,f⟫, mul_pos hgb hfa,?_⟩
  have lim : Tendsto (fun t => ⟪a, Perron.rescaled T θ t b⟫) atTop (𝓝 (⟪g,b⟫ * ⟪a,f⟫)) := by
    have H := ((innerSL ℝ a).continuous.tendsto _).comp (h.limit b)
    simpa [Perron.rank,Function.comp_def,real_inner_smul_right] using H
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change ⟪a,exp (θ*t) • T t b⟫ = _
  rw [real_inner_smul_right]
  exact congrArg (fun z : ℝ => exp (θ*t)*z)
    (endpointRectangle_pair (hk t ht) (state_meas J hidden _) (state_meas J hidden _) (hl t ht) ma mb)
end KiwiLean.R007.Gaussian
