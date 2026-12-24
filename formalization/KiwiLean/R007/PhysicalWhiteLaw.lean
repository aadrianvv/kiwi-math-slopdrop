import KiwiLean.R007.PhysicalLogIsometry
import KiwiLean.P4a.IsonormalLaw
import KiwiLean.P4a.CountableBarrier
/-! The exact change of the index from the physical size k to log k,
on all countable observation grids with arbitrary thresholds and signed
tests. The physical and logarithmic white noises need not share a space.
No invariance principle or approximation assumption occurs here. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω Ω' ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable ι]
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {J' : Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}

theorem physical_white_law
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) Q)
    (T : ℝ) (t a b : ι → ℝ) :
    P {w | ∀ i, J (a i • physicalLoad T (t i)) w ≤ b i} =
    Q {w | ∀ i, J' (a i • interior T (t i)) w ≤ b i} := by
  let v := fun i => a i • physicalLoad T (t i)
  let v' := fun i => a i • interior T (t i)
  apply KiwiLean.P4a.countable_barrier_eq (eval_process law v) (eval_process law' v')
    (fun _ => eval_meas J _) (fun _ => eval_meas J' _)
    (fun _ => eval_mean law _) (fun _ => eval_mean law' _)
  intro x y
  rw [eval_cov law,eval_cov law']
  simp [v,v',real_inner_smul_left,real_inner_smul_right,physical_log_gram]

#print axioms physical_white_law
end KiwiLean.R007.Gaussian
