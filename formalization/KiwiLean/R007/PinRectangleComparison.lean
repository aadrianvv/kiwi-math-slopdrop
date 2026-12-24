import KiwiLean.R007.ExteriorBoxMass
import KiwiLean.R007.PinEvents
import KiwiLean.R007.PinProjectionMass
/-! The two-sided white-noise box has a positive leading coefficient at the genuine causal Perron rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal Topology

theorem white_rectangle_prefactor_at {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {J' : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P')}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) P') {θ : ℝ}
    (R : ∀ {A B : Set State}, MeasurableSet A → MeasurableSet B →
      0 < ((noise (Fin 2)).restrict ({z : State | z 0 < 0})) A →
      0 < ((noise (Fin 2)).restrict ({z : State | z 0 < 0})) B →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => exp (θ*t) *
        (P'.restrict (window (state J' hidden) readout (grid t) 0)).real
          (((state J' hidden 0) ⁻¹' A) ∩ ((state J' hidden t) ⁻¹' B))) atTop (𝓝 c)) :
    ∀ l r : ℝ, l < r → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t => exp (θ*t) * P.real (freeGrid J t ∩ whiteBox J t l r) / independentPinMass l r) atTop (𝓝 c) := by
  intro l r h
  have ml : Measurable leftRead := by unfold leftRead; fun_prop
  have mr : Measurable rightRead := by unfold rightRead; fun_prop
  obtain ⟨d,hd,E⟩ := R (ml (measurableSet_Icc (a:=l) (b:=r))) (mr measurableSet_Icc)
    (left_projection_pos h) (right_projection_pos h)
  refine ⟨d / independentPinMass l r, div_pos hd (independentPinMass_pos h), (E.div_const _).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact congrArg (fun z : ℝ => exp (θ*t) * z / independentPinMass l r) (equal_rectangle law law' ht l r).symm

#print axioms white_rectangle_prefactor_at
end KiwiLean.R007.Gaussian
