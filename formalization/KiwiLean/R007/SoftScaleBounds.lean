import KiwiLean.R007.SoftWindowBound
import KiwiLean.R007.SoftCapApproximation
/-! A true soft scale is bounded above and separated from zero by the actual
hard persistence normalization, uniformly in the length of the window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem soft_scale_bounds {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {θ C D η : ℝ} (hD:0≤D) (hη:0<η) (HC:0<C)
    (H : Tendsto (fun t=>exp (θ*t)*P.real {w|∀q : ℚ,J (interior t (grid t q)) w≤0}) atTop (𝓝 C)) :
    ∃ M:ℝ,∀ᶠ t in atTop,C/2≤exp (θ*t)*softMass P J t D η ∧ exp (θ*t)*softMass P J t D η≤M := by
  obtain ⟨B,α,bp,_,K⟩:=finite_soft_polynomial law hη
  let k:=B*(1+D)^α
  have kp:0≤k:=mul_nonneg bp.le (Real.rpow_nonneg (by linarith) _)
  refine ⟨k*(C+1),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),H.eventually (gt_mem_nhds (show C<C+1 by linarith)),
    H.eventually (lt_mem_nhds (show C/2<C by linarith))] with t hT upper lower
  let h:=P.real {w|∀q : ℚ,J (interior t (grid t q)) w≤0}
  have low : h ≤ softMass P J t D η := by
    apply measureReal_mono _ (measure_ne_top P _)
    exact fun w hw q=>(hw q).trans (mul_nonneg hD (exp_pos _).le)
  have high : softMass P J t D η ≤ k*h := by
    simpa only [softMass,softProfile,h,k,zero_add] using K hT hD (grid t) (fun _=>0)
      (grid_mem (zero_le_one.trans hT)) (fun _=>le_rfl)
  refine ⟨lower.le.trans (mul_le_mul_of_nonneg_left low (exp_pos _).le),?_⟩
  exact (mul_le_mul_of_nonneg_left high (exp_pos _).le).trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left upper.le kp))
#print axioms soft_scale_bounds
end KiwiLean.R007.Gaussian
