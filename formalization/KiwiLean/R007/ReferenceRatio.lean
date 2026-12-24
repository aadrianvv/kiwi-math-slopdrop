import KiwiLean.R007.FiniteReferencePrefactor
/-! Identifies the finite-interval rate as *the same* rate as that of the
stationary causal cusp process. In fact the two pointwise-in-length survival
probabilities are asymptotic up to one positive multiplicative constant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem finite_to_stationary_ratio {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {I : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q) :
    let F := fun t => P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}
    let G := fun t => Q.real (window (state I hidden) readout (grid t) 0)
    ∃ θ C D : ℝ, 0 ≤ θ ∧ 0 < C ∧ 0 < D ∧
      Tendsto (fun t => exp (θ*t)*F t) atTop (𝓝 C) ∧
      Tendsto (fun t => exp (θ*t)*G t) atTop (𝓝 D) ∧
      Tendsto (fun t => F t/G t) atTop (𝓝 (C/D)) := by
  let F := fun t => P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}
  let G := fun t => Q.real (window (state I hidden) readout (grid t) 0)
  obtain ⟨θ,hθ,R⟩ := stationary_rectangle_prefactor law'
  obtain ⟨C,hC,f⟩ := finite_reference_prefactor_at law (white_rectangle_prefactor_at law law' R)
  have nz : 0 < ((noise (Fin 2)).restrict (negative readout)) univ :=
    Measure.measure_univ_pos.mpr (negative_nonzero (coord_law (0 : Fin 2)))
  obtain ⟨D,hD,H⟩ := R MeasurableSet.univ MeasurableSet.univ nz nz
  have g : Tendsto (fun t => exp (θ*t)*G t) atTop (𝓝 D) := by
    simpa [G,measureReal_def] using H
  refine ⟨θ,C,D,hθ,hC,hD,f,g,(f.div g hD.ne').congr' (Eventually.of_forall fun t => ?_)⟩
  apply mul_div_mul_left _ _ (exp_ne_zero _)
#print axioms finite_to_stationary_ratio
end KiwiLean.R007.Gaussian
