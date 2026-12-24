import KiwiLean.R007.ActualGaussian
import KiwiLean.P4a.CountableBarrier
import KiwiLean.P4a.WindowGrid
/-! The manuscript monitors above its negative wall; this is exactly the same probability as
monitoring below the positive wall, also for singular countable Gaussian laws. On a product
probability space two independent copies multiply the *entire* survival probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace Topology

theorem sign_barriers {E Ω ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Countable ι]
    {J : E →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (v : ι → E) (b : ι → ℝ) :
    P {w | ∀ i, -b i ≤ J (v i) w} = P {w | ∀ i, J (v i) w ≤ b i} := by
  let u := fun i => -(v i)
  have h (i : ι) : ⇑(J (u i)) =ᵐ[P] fun w => -J (v i) w := by
    change ⇑(J (-(v i))) =ᵐ[P] _
    rw [map_neg]
    exact Lp.coeFn_neg _
  refine (measure_congr (t := {w | ∀ i, J (u i) w ≤ b i}) ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr h] with w H
    apply propext
    exact forall_congr' fun i => by rw [H i]; exact neg_le_comm
  apply countable_barrier_eq (eval_process law u) (eval_process law v)
    (fun _ => eval_meas J _) (fun _ => eval_meas J _) (fun _ => eval_mean law _) (fun _ => eval_mean law _)
  intro i j
  simp only [eval_cov law,u,inner_neg_left,inner_neg_right,neg_neg]

theorem independent_survival_pair {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : ℝ → Set Ω) {θ C : ℝ} (p : Tendsto (fun t => exp (θ*t)*P.real (A t)) atTop (𝓝 C)) :
    Tendsto (fun t => exp (2*θ*t)*(P.prod P).real (A t ×ˢ A t)) atTop (𝓝 (C^2)) := by
  refine (p.pow 2).congr' (Eventually.of_forall fun t => ?_)
  change (exp (θ*t)*P.real (A t))^2 = _
  simp only [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul, mul_pow]
  rw [←Real.exp_nat_mul,show (2:ℕ)*(θ*t)=2*θ*t by push_cast;ring,pow_two ((P (A t)).toReal)]

#print axioms sign_barriers
#print axioms independent_survival_pair
end KiwiLean.R007.Gaussian
