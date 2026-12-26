import KiwiLean.R007.PinRectangles
/-! Match the full stationary event and all exterior pin strips at the same actual rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem stationary_pin_and_whole {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {I : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q) :
    let G := fun t => Q.real (window (state I hidden) readout (grid t) 0)
    ∃ θ D : ℝ, 0≤θ ∧ 0<D ∧ Tendsto (fun t => exp (θ*t)*G t) atTop (𝓝 D) ∧
       ∀ l r : ℝ, l<r → ∃ z : ℝ, 0<z ∧ Tendsto (fun t => exp (θ*t)*P.real (freeGrid J t ∩ whiteBox J t l r)/independentPinMass l r) atTop (𝓝 z) := by
  let G := fun t => Q.real (window (state I hidden) readout (grid t) 0)
  obtain ⟨θ,hθ,R⟩ := stationary_rectangle_prefactor law'
  have nz : 0 < ((noise (Fin 2)).restrict (negative readout)) univ :=
    Measure.measure_univ_pos.mpr hidden_negative_nonzero
  obtain ⟨D,hD,H⟩ := R MeasurableSet.univ MeasurableSet.univ nz nz
  have g : Tendsto (fun t => exp (θ*t)*G t) atTop (𝓝 D) := by
    simpa [G,measureReal_def] using H
  exact ⟨θ,D,hθ,hD,g,white_rectangle_prefactor_at law law' R⟩
#print axioms stationary_pin_and_whole
end KiwiLean.R007.Gaussian
