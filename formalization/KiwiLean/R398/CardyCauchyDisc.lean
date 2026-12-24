import KiwiLean.R398.CardyCauchyKernel
import KiwiLean.R398.CardyCauchyAngular
import Mathlib.MeasureTheory.Integral.Prod

/-! The exact Cauchy area potential of a disk with constant density.
The computation splits the radial Fubini integral at `‖z‖`, with
no assertion at the single exceptional radius. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Metric Complex MeasureTheory Filter Real
open scoped ENNReal ComplexConjugate Topology
noncomputable section

private theorem polar_integrable_target {F : ℂ → ℂ} (Fm : Measurable F) (Fi : Integrable F) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • F (Complex.polarCoord.symm p)) polarCoord.target := by
  have pm : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  refine ⟨(measurable_fst.smul (Fm.comp pm)).aestronglyMeasurable,?_⟩
  -- Extract the radial Jacobian from the finite integral of the norm.
  have finite := Fi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm, ← Complex.lintegral_comp_polarCoord_symm] at finite
  apply lt_of_le_of_lt _ finite
  apply le_of_eq
  apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p hp
  have ppos : 0 < p.1 := hp.1
  change ‖p.1 • F (Complex.polarCoord.symm p)‖ₑ =
    ENNReal.ofReal p.1 • ‖F (Complex.polarCoord.symm p)‖ₑ
  rw [enorm_smul,Real.enorm_eq_ofReal_abs,abs_of_pos ppos,smul_eq_mul]

theorem integrable_cauchy_ball_origin {z : ℂ} {R : ℝ} (hz : z ∈ ball (0:ℂ) R) :
    IntegrableOn (fun w : ℂ => (z-w)⁻¹) (ball 0 R) := by
  have huge := (integrable_inv_dist_ball z (2*R)).mono_set (show ball (0:ℂ) R ⊆ ball z (2*R) by
    intro w hw
    have d := dist_triangle w 0 z
    rw [dist_comm (0:ℂ) z] at d
    change dist w 0 < R at hw
    change dist z 0 < R at hz
    change dist w z < 2*R
    linarith only [d,hw,hz])
  apply huge.mono' ((measurable_const.sub measurable_id).inv.aestronglyMeasurable)
  exact Eventually.of_forall fun w => by
    change ‖(z-w)⁻¹‖ ≤ (dist w z)⁻¹
    rw [norm_inv,← dist_eq_norm,dist_comm z w]

theorem integral_cauchy_ball_origin {z : ℂ} {R : ℝ} (hz : z ∈ ball (0:ℂ) R) :
    (∫ w : ℂ in ball 0 R, (z-w)⁻¹) = (Real.pi:ℂ)*conj z := by
  let G : ℂ → ℂ := fun w => (z-w)⁻¹
  let F : ℂ → ℂ := (ball 0 R).indicator G
  let T := fun p : ℝ × ℝ => p.1 • F (Complex.polarCoord.symm p)
  have gm : Measurable G := (measurable_const.sub measurable_id).inv
  have fm : Measurable F := gm.indicator measurableSet_ball
  have fi : Integrable F := (integrable_indicator_iff measurableSet_ball).2 (integrable_cauchy_ball_origin hz)
  have ti := polar_integrable_target fm fi
  have eqprod : ((volume : Measure ℝ).restrict (Ioi 0)).prod
      ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)) =
      (volume : Measure (ℝ × ℝ)).restrict polarCoord.target := by
    exact Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _ _
  change (∫ w : ℂ in ball 0 R, G w) = _
  rw [← integral_indicator measurableSet_ball]
  change (∫ w : ℂ, F w) = _
  rw [← Complex.integral_comp_polarCoord_symm F]
  change (∫ p : ℝ × ℝ in polarCoord.target, T p) = _
  have ti' : Integrable T (((volume : Measure ℝ).restrict (Ioi 0)).prod
      ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [eqprod]
    exact ti
  rw [← eqprod,integral_prod T ti']
  have zn : ‖z‖ < R := by simpa only [mem_ball,dist_zero_right] using hz
  have angular (r : ℝ) (rp : 0 < r) (neq : r ≠ ‖z‖) :
      (∫ θ in Ioo (-Real.pi) Real.pi, T (r,θ)) =
        (Ioo (0:ℝ) ‖z‖).indicator (fun u : ℝ => u • ((2*Real.pi) • z⁻¹)) r := by
    by_cases h : r < R
    · have eq (θ : ℝ) : T (r,θ) = r • G (Complex.polarCoord.symm (r,θ)) := by
        have mem : Complex.polarCoord.symm (r,θ) ∈ ball (0:ℂ) R := by
          rw [mem_ball_zero_iff,norm_polarCoord_symm,abs_of_pos rp]
          exact h
        change r • (ball 0 R).indicator G (Complex.polarCoord.symm (r,θ)) = _
        rw [indicator_of_mem mem]
      simp_rw [eq]
      rw [integral_smul,angular_integral_eq_circleAverage]
      rcases lt_or_gt_of_ne neq with low|high
      · rw [indicator_of_mem (show r ∈ Ioo (0:ℝ) ‖z‖ from ⟨rp,low⟩)]
        exact congrArg (fun w : ℂ => r • ((2*Real.pi) • w)) (circleAverage_cauchy_outside rp low)
      · rw [indicator_of_notMem (show r ∉ Ioo (0:ℝ) ‖z‖ from fun hr => high.not_ge hr.2.le)]
        change r • ((2*Real.pi) • circleAverage (fun w : ℂ => (z-w)⁻¹) 0 r) = 0
        rw [circleAverage_cauchy_inside high,smul_zero,smul_zero]
    · have eq (θ : ℝ) : T (r,θ) = 0 := by
        have mem : Complex.polarCoord.symm (r,θ) ∉ ball (0:ℂ) R := by
          rw [mem_ball_zero_iff,norm_polarCoord_symm,abs_of_pos rp]
          exact h
        change r • (ball 0 R).indicator G (Complex.polarCoord.symm (r,θ)) = 0
        rw [indicator_of_notMem mem,smul_zero]
      simp_rw [eq,integral_zero]
      rw [indicator_of_notMem (show r ∉ Ioo (0:ℝ) ‖z‖ from fun hr => h (hr.2.trans zn))]
  have ae : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0), r ≠ ‖z‖ :=
    ae_restrict_of_ae (by simp [ae_iff])
  have vv :
      (∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, T (r,θ)) =
      ∫ r in Ioi (0 : ℝ), (Ioo (0:ℝ) ‖z‖).indicator (fun u : ℝ => u • ((2*Real.pi) • z⁻¹)) r := by
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi,ae] with r rp neq
    exact angular r rp neq
  rw [vv,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self]
  have radial : ∫ r : ℝ in Ioo 0 ‖z‖, r = ‖z‖^2/2 := by
    rw [restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le (norm_nonneg z),
      integral_id,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
  have conj_eq : ((‖z‖^2:ℝ):ℂ)*z⁻¹ = conj z := by
    by_cases ez : z=0
    · simp [ez]
    · rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
      field_simp
  rw [integral_smul_const,radial,Complex.real_smul,Complex.real_smul]
  push_cast
  calc
    _ = (Real.pi:ℂ)*(((‖z‖^2:ℝ):ℂ)*z⁻¹) := by push_cast;ring
    _ = _ := by rw [conj_eq]

#print axioms integral_cauchy_ball_origin

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

