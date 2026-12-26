import KiwiLean.R033.BrownianPath
import KiwiLean.R033.BrownianTransfer
import KiwiLean.P4b.FBMQuarterLaw
/-! Pairing the genuine Brownian-path readout with any L2 random
variable commutes with the deterministic integral. Its covariance is
exactly that of the prescribed physical Kac window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology

theorem primitiveOutput_congr {a b:ℝ} (ab:a≤b) (t:ℝ) {W V:ℝ→ℝ}
    (eq:∀y∈Icc a b,W y=V y):primitiveOutput a b t W=primitiveOutput a b t V:=by
  have E:(∫y in a..b,pulse t y*W y)=∫y in a..b,pulse t y*V y:=by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le ab] at hy
    change pulse t y*W y=pulse t y*V y
    rw [eq y hy]
  simp only [primitiveOutput,E,eq _ ⟨ab,le_rfl⟩]

theorem brownianPulse_weighted (F:FBM (1/2)) {a b:ℝ} (ab:a<b) {Y:F.Ω→ℝ} (hY:MemLp Y 2 F.μ) (t:ℝ):
    (∫ω,Y ω*brownianPulse F ab.le t ω ∂F.μ)=primitiveOutput a b t (fun y=>∫ω,Y ω*F.B (y-a) ω ∂F.μ):=by
  let Z:=fun ω=>Y ω • F.block (b-a) ω
  have hi:Integrable Z F.μ:=memLp_one_iff_integrable.mp (hY.smul (F.block_law _).memLp_two)
  have he(ω:F.Ω):Y ω*brownianPulse F ab.le t ω=blockPulse ab.le t (Z ω):=(map_smul (blockPulse ab.le t) (Y ω) (F.block (b-a) ω)).symm
  simp_rw [he]
  rw [(blockPulse ab.le t).integral_comp_comm hi]
  change primitiveOutput a b t (readPath a b (∫ω,Z ω ∂F.μ))=_
  apply primitiveOutput_congr ab.le t
  intro y hy
  unfold readPath
  rw [ContinuousMap.integral_apply hi]
  apply integral_congr_ae;filter_upwards with ω
  change Y ω*F.block (b-a) ω (rescale (b-a) (y-a))=_
  rw [F.block_rescale (sub_pos.mpr ab) (sub_nonneg.mpr hy.1) (sub_le_sub_right hy.2 a)]
theorem brownianPulse_centered (F:FBM (1/2)) {a b:ℝ} (ab:a<b) (t:ℝ):
    (∫ω,brownianPulse F ab.le t ω ∂F.μ)=0:=by
  have h:=brownianPulse_weighted F ab (Y:=fun _=>1) (memLp_const (1:ℝ)) t
  simpa only [one_mul,F.centered,primitiveOutput,mul_zero,intervalIntegral.integral_zero,add_zero] using h

theorem brownian_mixed_min (F:FBM (1/2)) {a y z:ℝ} (ay:a≤y) (az:a≤z):
    (∫ω,F.B (z-a) ω*F.B (y-a) ω ∂F.μ)=min y z-a:=by
  rcases le_total y z with h|h
  · rw [min_eq_left h];simp_rw [mul_comm (F.B (z-a) _) (F.B (y-a) _)]
    exact F.brownian_second (sub_nonneg.mpr ay) (sub_le_sub_right h a)
  · rw [min_eq_right h];exact F.brownian_second (sub_nonneg.mpr az) (sub_le_sub_right h a)

theorem brownianPulse_pairing (F:FBM (1/2)) {a b z:ℝ} (ab:a<b) (az:a≤z) (zb:z≤b) (t:ℝ):
    (∫ω,F.B (z-a) ω*brownianPulse F ab.le t ω ∂F.μ) = ∫y in a..z,pulse t y:=by
  rw [brownianPulse_weighted F ab (F.gaussian.hasGaussianLaw_eval _).memLp_two]
  exact (primitiveOutput_congr ab.le t (fun y hy=>brownian_mixed_min F hy.1 az)).trans (primitiveOutput_min az zb t)

theorem brownianPulse_second (F:FBM (1/2)) {a b:ℝ} (ab:a<b) (s t:ℝ):
    (∫ω,brownianPulse F ab.le s ω*brownianPulse F ab.le t ω ∂F.μ) = ∫y in a..b,pulse t y*pulse s y:=by
  rw [brownianPulse_weighted F ab ((brownianPulse_gaussian F ab.le).hasGaussianLaw_eval s).memLp_two]
  apply (primitiveOutput_congr ab.le t (V:=fun y=>∫z in a..y,pulse s z) _).trans (primitiveOutput_twice a b t s)
  intro y hy
  simp_rw [mul_comm (brownianPulse F ab.le s _) (F.B (y-a) _)]
  exact brownianPulse_pairing F ab hy.1 hy.2 s
#print axioms brownianPulse_second
end KiwiLean.R033
