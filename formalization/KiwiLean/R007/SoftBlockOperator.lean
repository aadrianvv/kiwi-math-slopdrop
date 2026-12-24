import KiwiLean.R007.SoftBlockBand
import KiwiLean.R007.SoftEndpointPrice
import KiwiLean.P4a.MovingKernel
/-! Uniform comparison in operator norm for the two actual block transitions,
with an arbitrary nonconstant barrier (not merely a scalar pin). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace symmDiff

theorem soft_block_operator {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    let Z := state J hidden
    let π := noise (Fin 2)
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (s : ℝ) (b f : ℚ → ℝ) (u : ℝ), 0 ≤ u → (∀ q, |b q-f q| ≤ u) →
      let X := fun w => (Z s w,Z (s+1) w)
      ‖Moving.transition P X π (causalBlock J s b) - Moving.transition P X π (causalBlock J s f)‖ ≤
        C * ((2*u)/exp (-1/2))^δ := by
  let Z := state J hidden
  obtain ⟨C,δ,Cp,δp,H⟩ := Moving.transition_bound (real_endpoint_super law 0 (t:=1) zero_lt_one)
  refine ⟨C,δ,Cp,δp,?_⟩
  intro s b f u hu he
  let X := fun w => (Z s w,Z (s+1) w)
  let Y := fun w => (Z 0 w,Z (0+1) w)
  have eq : P.map X = P.map Y := by
    have H := ((actual_markov_state J law).2 s).comp ((measurable_pi_apply (0:ℝ)).prodMk (measurable_pi_apply (1:ℝ)))
    simpa only [X,Y,Function.comp_def,zero_add,add_zero] using H.map_eq.symm
  refine (H X ((state_meas J hidden _).prodMk (state_meas J hidden _)) eq _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ Cp.le
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg (causal_block_disagreement law s b f hu he) δp.le

#print axioms soft_block_operator
end KiwiLean.R007.Gaussian
