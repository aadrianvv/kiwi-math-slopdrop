import KiwiLean.R033.PrimitiveProfile
import KiwiLean.P4b.FBMProcess
/-! An actual continuous linear path functional on a Brownian unit
sample. Finite lists are jointly Gaussian by image of the same path,
rather than by adjoining a separate Gaussian of matching variance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology

def readPath (a b:ℝ) (f:C(I,ℝ)) (y:ℝ):ℝ:= f (rescale (b-a) (y-a))
theorem readPath_cont (a b:ℝ) (f:C(I,ℝ)):Continuous (readPath a b f):=
  f.continuous.comp ((rescale_continuous (b-a)).comp (continuous_id.sub continuous_const))

def blockPulse {a b:ℝ} (ab:a≤b) (t:ℝ):C(I,ℝ)→L[ℝ]ℝ:=
  LinearMap.mkContinuous {
    toFun:=fun f=>primitiveOutput a b t (readPath a b f)
    map_add':=fun f g=>by
      have cp:Continuous (pulse t):=by unfold pulse;fun_prop
      simp only [primitiveOutput,readPath,ContinuousMap.add_apply,mul_add]
      have Ia:IntervalIntegrable (fun y=>pulse t y*f (rescale (b-a) (y-a))) volume a b:=
        (cp.mul (readPath_cont a b f)).intervalIntegrable a b
      have Ib:IntervalIntegrable (fun y=>pulse t y*g (rescale (b-a) (y-a))) volume a b:=
        (cp.mul (readPath_cont a b g)).intervalIntegrable a b
      rw [intervalIntegral.integral_add Ia Ib]
      ring
    map_smul':=fun c f=>by
      simp only [primitiveOutput,readPath,ContinuousMap.smul_apply,smul_eq_mul]
      change _=c*_
      rw [show (fun y=>pulse t y*(c*f (rescale (b-a) (y-a))))=
        fun y=>c*(pulse t y*f (rescale (b-a) (y-a))) by funext y;ring,intervalIntegral.integral_const_mul]
      ring }
    (pulse t a) (fun f=>by
      rw [Real.norm_eq_abs]
      exact primitiveOutput_le ab t _ (readPath_cont _ _ _) (fun y _=>f.norm_coe_le_norm (rescale (b-a) (y-a))))

def brownianPulse (F:FBM (1/2)) {a b:ℝ} (ab:a≤b) (t:ℝ) (w:F.Ω):ℝ:=
  blockPulse ab t (F.block (b-a) w)
theorem brownianPulse_gaussian (F:FBM (1/2)) {a b:ℝ} (ab:a≤b):
    IsGaussianProcess (brownianPulse F ab) F.μ where
  hasGaussianLaw J:=by
    let L:C(I,ℝ)→L[ℝ](J→ℝ):=ContinuousLinearMap.pi fun i=>blockPulse ab (i.val:ℝ)
    have E:(fun w=>J.restrict (fun t=>brownianPulse F ab t w))=L∘F.block (b-a):=rfl
    rw [E];exact (F.block_law _).map _
theorem brownianPulse_meas (F:FBM (1/2)) {a b:ℝ} (ab:a≤b) (t:ℝ):
    Measurable (brownianPulse F ab t):=(blockPulse ab t).measurable.comp (F.block_measurable _)
theorem brownianPulse_physical (F:FBM (1/2)) {a b:ℝ} (ab:a<b) (t:ℝ) (w:F.Ω):
    brownianPulse F ab.le t w=primitiveOutput a b t (fun y=>F.B (y-a) w):=by
  change primitiveOutput a b t (readPath a b (F.block (b-a) w))=_
  have eq(y:ℝ)(hy:y∈Icc a b):readPath a b (F.block (b-a) w) y=F.B (y-a) w:=
    F.block_rescale (sub_pos.mpr ab) (sub_nonneg.mpr hy.1) (sub_le_sub_right hy.2 a) w
  unfold primitiveOutput
  rw [eq b ⟨ab.le,le_rfl⟩]
  congr 2
  apply intervalIntegral.integral_congr
  intro y hy;rw [uIcc_of_le ab.le] at hy
  change pulse t y*readPath a b (F.block (b-a) w) y=pulse t y*F.B (y-a) w
  rw [eq y hy]

theorem brownianPulse_bound (F:FBM (1/2)) {a b:ℝ} (ab:a≤b) (t:ℝ) (w:F.Ω):
    |brownianPulse F ab t w|≤pulse t a*‖F.block (b-a) w‖:=
  primitiveOutput_le ab t _ (readPath_cont _ _ _) (fun y _=>(F.block (b-a) w).norm_coe_le_norm (rescale (b-a) (y-a)))
#print axioms brownianPulse_gaussian
#print axioms brownianPulse_bound
end KiwiLean.R033
