import KiwiLean.R007.PinFamilyGram
import KiwiLean.P4a.CountableBarrier
/-! Identical joint countable signed-test laws of the state-pinned causal
process and the exterior-noise-pinned two-sided process. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem signed_grid_tests {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {J' : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P')}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) P')
    {ι : Type} [Countable ι] {T : ℝ} (hT : 0 ≤ T) (q : ι → ℚ ⊕ Bool) (a b : ι → ℝ) :
    P {w | ∀ i, J (a i • whiteFamily T (q i)) w ≤ b i} =
    P' {w | ∀ i, J' (a i • causalFamily T (q i)) w ≤ b i} := by
  let v := fun i => a i • whiteFamily T (q i)
  let v' := fun i => a i • causalFamily T (q i)
  apply countable_barrier_eq (eval_process law v) (eval_process law' v')
    (fun _ => eval_meas J _) (fun _ => eval_meas J' _)
    (fun _ => eval_mean law _) (fun _ => eval_mean law' _)
  intro x y
  rw [eval_cov law,eval_cov law']
  simp [v,v',real_inner_smul_left,real_inner_smul_right,white_causal_gram hT]
#print axioms signed_grid_tests
end KiwiLean.R007.Gaussian
