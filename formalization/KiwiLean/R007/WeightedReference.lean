import KiwiLean.R007.BoundedPricePair
import KiwiLean.R007.KilledReferenceFlow
/-! An arbitrary pair of bounded Borel cap weights is admissible in the
actual normalized killed-state law. Both limiting factors are fixed
linear Perron projections; the weights may have zero mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace Topology
abbrev StateCap := {u : State → ℝ // Measurable u ∧ ∀ x,u x∈Icc 0 1}

theorem weighted_reference_prefactor {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    let Z := state J hidden
    ∃ (θ : ℝ) (left right : StateCap → ℝ),0≤θ ∧ ∀ A B : StateCap,
      Tendsto (fun t => exp (θ*t) *
        (∫⁻ w,ENNReal.ofReal (A.val (Z 0 w))*ENNReal.ofReal (B.val (Z t w))
          ∂P.restrict (window Z readout (grid t) 0)).toReal) atTop (𝓝 (right B*left A)) := by
  let Z := state J hidden
  let ν := (noise (Fin 2)).restrict (negative readout)
  obtain ⟨T,K,θ,δ,C,f,g,asympt,hk,pair⟩ := causal_killed_asymptotic law
  have H (A : StateCap) : MemLp A.val 2 ν :=
    memLp_of_bounded (Eventually.of_forall A.property.2) A.property.1.aestronglyMeasurable 2
  let v := fun A : StateCap => (H A).toLp A.val
  refine ⟨θ,(fun A => ⟪v A,f⟫),(fun B => ⟪g,v B⟫),asympt.rate,?_⟩
  intro A B
  have L : Tendsto (fun t => ⟪v A,Perron.rescaled T θ t (v B)⟫) atTop (𝓝 (⟪g,v B⟫*⟪v A,f⟫)) := by
    have e := ((innerSL ℝ (v A)).continuous.tendsto _).comp (asympt.limit (v B))
    simpa [Perron.rank,Function.comp_def,real_inner_smul_right] using e
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change ⟪v A,exp (θ*t) • T t (v B)⟫=_
  rw [real_inner_smul_right]
  exact congrArg (fun z : ℝ => exp (θ*t)*z)
    (bounded_price_pair (hk t ht) (state_meas J hidden 0) (state_meas J hidden t) (pair t ht)
      A.property.1 B.property.1 (Eventually.of_forall A.property.2) (Eventually.of_forall B.property.2)
      (H A).coeFn_toLp (H B).coeFn_toLp)

#print axioms weighted_reference_prefactor
end KiwiLean.R007.Gaussian
