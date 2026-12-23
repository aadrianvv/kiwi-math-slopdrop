import KiwiLean.S0002.NegativeTrialIntegral
import KiwiLean.S0002.NegativeTrialSmooth
import KiwiLean.S0002.SmoothPathUpper
import KiwiLean.S0002.ActualGirthInfimum

/-! Concrete negative endpoint for all sufficiently small nonzero ε,
now as an actual physical antipodal path on the norm sphere. -/
namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real Set NormedSpace
open _root_.KiwiLean.S0002.Pullback Arclength GaugeMetric GirthContinuity
open scoped NNReal ENNReal Interval

theorem q_even (x : E) : q (-x)=q x := by
  unfold q NegativeRDirection.quartic Perturbation.rIn
  rw [map_neg]
  simp only [Pi.neg_apply]
  ring

theorem U_antiperiodic (ε : ℝ) : Function.Antiperiodic (fun t ↦ U t ε) π := by
  intro t
  change U (t+π) ε = -U t ε
  have ba : b (t+π)= -b t := by simp [b,orbitPoint,Real.cos_add_pi,Real.sin_add_pi,neg_smul,add_comm]
  have ea : η (t+π)= -η t := by
    unfold η
    rw [show 3*(t+π)=3*t+π+2*π by ring,Real.sin_add_two_pi,Real.sin_add_pi];ring
  unfold U
  rw [ba,ea]
  have den : trialDen (-η t) ε=trialDen (η t) ε := by unfold trialDen;congr 1;ring
  unfold trialPoint
  rw [den,mul_neg,neg_smul,←neg_add,smul_neg]

theorem U_smooth (ε : ℝ) : ContDiff ℝ 1 (fun t ↦ U t ε) := by
  have bs : ContDiff ℝ 1 b := by unfold b orbitPoint; fun_prop
  have es : ContDiff ℝ 1 η := by unfold η;fun_prop
  have d : ContDiff ℝ 1 (fun t ↦ trialDen (η t) ε) := by
    unfold trialDen
    exact (show ContDiff ℝ 1 (fun t : ℝ => 1+(ε*η t)^2) by fun_prop).sqrt (fun _ => by positivity)
  exact (d.inv (fun t => (trialDen_pos (η t) ε).ne')).smul (bs.add ((contDiff_const.mul es).smul contDiff_const))

/-- The negative endpoint needs only the actual norm with this precisely
specified radial gauge. No assumption on the actual girth. -/
theorem negative_actual_endpoint : ∃ δ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
    ∀ N : AddGroupNorm E, (∀ x,N x=Pullback.gauge q ε x) →
    (∀ a : ℝ,∀ x : E,N (a • x)=|a| * N x) →
    (∃ K : ℝ≥0,∀ x : E,N x≤K*‖x‖) →
    (∀ x : E,‖x‖=1→N (radial q ε x)=1) →
    ∃ w : PhysicalHalfPath N, physicalLength w<2*π := by
  obtain ⟨δ,dp,H⟩ := negative_length_from_joint_smooth density_joint_smooth
  refine ⟨δ,dp,?_⟩
  intro ε hp he N eqN hom up unit
  obtain ⟨K,hK⟩ := up
  obtain ⟨w,wc,wb,wu,wa,hw⟩ := smooth_path_upper N q ε (q_smooth 1) q_even eqN hom hK unit
    (fun t ↦ U t ε) (U_smooth ε) (fun t ↦ U_unit t ε) (U_antiperiodic ε)
  exact ⟨⟨w,wc,wb,wu,wa⟩,hw.trans_lt (H ε hp he)⟩

#print axioms negative_actual_endpoint
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial
