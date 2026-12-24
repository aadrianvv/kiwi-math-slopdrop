import KiwiLean.R007.PinProjectionMass
import KiwiLean.R007.PinEvents
import KiwiLean.R007.KilledReference
/-! Nonasymptotic strict support for genuine white-noise pins and the free path event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal Topology

/-- Strict positivity at a fixed duration, not just eventual positivity at the
Perron scale. In particular this supplies a uniform unit-block support event. -/
theorem white_rectangle_positive {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {t a b : ℝ} (ht : 0 < t) (hab : a < b) :
    0 < P.real (freeGrid J t ∩ whiteBox J t a b) := by
  obtain ⟨Ω',m,P',hP',J',L'⟩ := exists_family KiwiLean.P4a.Driving
  let Z := state J' hidden
  let ν := (noise (Fin 2)).restrict (negative readout)
  let A := leftRead ⁻¹' Icc a b
  let B := rightRead ⁻¹' Icc a b
  let Q := P'.restrict (window Z readout (grid t) 0)
  let z := fun w => (Z 0 w,Z t w)
  have Apos : 0 < ν A := left_projection_pos hab
  have Bpos : 0 < ν B := right_projection_pos hab
  have zm : Measurable z := (state_meas J' hidden _).prodMk (state_meas J' hidden _)
  have am : MeasurableSet A := (show Measurable leftRead by unfold leftRead;fun_prop) measurableSet_Icc
  have bm : MeasurableSet B := (show Measurable rightRead by unfold rightRead;fun_prop) measurableSet_Icc
  have ac : ν.prod ν ≪ Q.map z := by
    simpa only [zero_add] using (hidden_killed L' 0 ht).equivalent.2
  have nz : Q.map z (A ×ˢ B) ≠ 0 := by
    intro h
    exact (mul_pos Apos Bpos).ne' ((Measure.prod_prod A B).symm.trans (ac h))
  rw [Measure.map_apply zm (am.prod bm)] at nz
  rw [equal_rectangle law L' ht.le]
  exact ENNReal.toReal_pos nz (measure_ne_top Q _)

#print axioms white_rectangle_positive
end KiwiLean.R007.Gaussian
