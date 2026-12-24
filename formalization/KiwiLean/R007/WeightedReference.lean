import KiwiLean.R007.WeightedPerronCaps
import KiwiLean.R007.KilledReferenceFlow
/-! An arbitrary pair of bounded Borel cap weights is admissible in the
actual normalized killed-state law. Both limiting factors are fixed
linear Perron projections; the weights may have zero mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace Topology
abbrev StateCap := BorelCap State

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
  obtain ⟨l,r,lim⟩:=weighted_perron_caps (state_meas J hidden) asympt hk pair
  exact ⟨θ,l,r,asympt.rate,lim⟩
end KiwiLean.R007.Gaussian
