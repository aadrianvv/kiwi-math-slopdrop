import KiwiLean.R007.LogCellTilt
import KiwiLean.R007.ReferenceRatePositive

/-! # The common stationary persistence exponent controls the shifted log tests -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Gaussian KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal Classical Topology RealInnerProductSpace MeasureTheory ProbabilityTheory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem exact_interval {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {I : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q) (a T : ℝ) :
    P.real (softInterval J a T 0) =
      Q.real (KiwiLean.P4a.window (KiwiLean.P4a.state I Gaussian.hidden) readout (KiwiLean.P4a.grid T) 0) := by
  let v (i : ℚ) := (Gaussian.hidden 0).load (0 + KiwiLean.P4a.grid T i)
  have he (i j : ℚ) : ⟪tests a T i,tests a T j⟫ = ⟪v i,v j⟫ := by
    unfold tests v
    rw [inner_neg_left,inner_neg_right,neg_neg,load_inner,hidden_position,
      add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  have hm : MeasurableSet {z : ℚ → ℝ | ∀ i, z i ≤ 0} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  exact congrArg ENNReal.toReal ((joint_gram_law law law' _ _ he).measure_mem_eq hm)

theorem shifted_prefactor [IsProbabilityMeasure P]
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ D : ℝ, 0 < θ ∧ 0 < D ∧
      Tendsto (fun t => exp (θ*t) * P.real (softInterval J 0 t 0)) atTop (𝓝 D) ∧
      ∀ r : ℝ, 1 < r → ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop,
        ∀ a δ : ℝ, 0 ≤ a → δ ≤ envelope (a+T) →
          P.real (softInterval J a T δ) ≤ B*exp (-(θ*(1-1/r)*T)) := by
  obtain ⟨Ω',m,Q,p,I,law'⟩ := exists_family KiwiLean.P4a.Driving
  obtain ⟨θ,C,D,hθ,_,hD,_,hg,_⟩ := matched_positive_prefactors law law'
  refine ⟨θ,D,hθ,hD,?_,?_⟩
  · simp_rw [exact_interval law law' 0]
    exact hg
  intro r hr
  have hr' : 0 < r := by linarith
  have hr0 : 0 ≤ 1 - 1/r := sub_nonneg.mpr ((div_le_iff₀ hr').mpr (by linarith))
  obtain ⟨B,hB,h⟩ := uniform_tilt law hr
  refine ⟨B*(D+1)^(1-1/r),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),hg.eventually (gt_mem_nhds
    (by linarith : D < D+1))] with T ht ht'
  intro a δ ha hd
  apply (h a T δ ha ht hd).trans
  have h1 : P.real (softInterval J a T 0) ≤ (D+1)*exp (-(θ*T)) := by
    rw [exact_interval law law',exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
    exact ht'.le
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg h1 hr0) hB.le).trans_eq
  rw [Real.mul_rpow (by positivity) (exp_pos _).le,← Real.exp_mul,← mul_assoc]
  congr 2
  ring

#print axioms shifted_prefactor
end KiwiLean.R007.Switch.Low
