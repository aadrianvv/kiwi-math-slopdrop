import KiwiLean.R033.EndpointSmoothCovariance
import KiwiLean.R033.BrownianPath
/-! Genuine, jointly Gaussian physical Brownian observations for all smooth
weights, both signs of the derivative allowed, driven by one continuous path. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology

structure SmoothWeight where
  w : ℝ→ℝ
  d : ℝ→ℝ
  cd : Continuous d
  fd : ∀y, HasDerivAt w (d y) y

def SmoothWeight.slopeCap (g:SmoothWeight)(a b:ℝ):ℝ:=sSup ((fun y=>|g.d y|) '' Icc a b)
theorem SmoothWeight.le_slopeCap (g:SmoothWeight){a b y:ℝ}(hy:y∈Icc a b):
    |g.d y|≤g.slopeCap a b:=le_csSup (isCompact_Icc.bddAbove_image g.cd.abs.continuousOn) ⟨y,hy,rfl⟩

def smoothBlock {a b:ℝ}(ab:a≤b) (g:SmoothWeight):C(I,ℝ)→L[ℝ]ℝ:=
  LinearMap.mkContinuous {
    toFun:=fun f=>endpointIntegral a b g.w g.d (readPath a b f)
    map_add':=fun f h=>by
      simp only [endpointIntegral,readPath,ContinuousMap.add_apply,mul_add]
      have Ia:IntervalIntegrable (fun y=>g.d y*f (rescale (b-a) (y-a))) volume a b:=
        (g.cd.mul (readPath_cont a b f)).intervalIntegrable a b
      have Ib:IntervalIntegrable (fun y=>g.d y*h (rescale (b-a) (y-a))) volume a b:=
        (g.cd.mul (readPath_cont a b h)).intervalIntegrable a b
      rw [intervalIntegral.integral_add Ia Ib]
      ring
    map_smul':=fun c f=>by
      simp only [endpointIntegral,readPath,ContinuousMap.smul_apply,smul_eq_mul]
      change _=c*_
      rw [show (fun y=>g.d y*(c*f (rescale (b-a) (y-a))))=
        fun y=>c*(g.d y*f (rescale (b-a) (y-a))) by funext y;ring,intervalIntegral.integral_const_mul]
      ring }
    (|g.w b|+g.slopeCap a b*(b-a)) (fun f=>by
      rw [Real.norm_eq_abs]
      change |g.w b*f (rescale (b-a) (b-a))-(∫y in a..b,g.d y*f (rescale (b-a) (y-a)))|≤_
      have cap:0≤g.slopeCap a b:=(abs_nonneg _).trans (g.le_slopeCap (y:=a) ⟨le_rfl,ab⟩)
      have intBound:|∫y in a..b,g.d y*f (rescale (b-a) (y-a))|≤(g.slopeCap a b*‖f‖)*(b-a):=by
        rw [←Real.norm_eq_abs (∫y in a..b,g.d y*f (rescale (b-a) (y-a)))]
        refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=g.slopeCap a b*‖f‖) ?_) ?_
        rotate_left
        · rw [abs_of_nonneg (sub_nonneg.mpr ab)]
        intro y hy
        rw [uIoc_of_le ab] at hy
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (g.le_slopeCap ⟨hy.1.le,hy.2⟩) (f.norm_coe_le_norm _) (abs_nonneg _) cap
      apply (abs_sub ..).trans
      rw [abs_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)) intBound).trans_eq (by ring))

def smoothBrown (F:FBM (1/2)){a b:ℝ}(ab:a≤b)(g:SmoothWeight)(ω:F.Ω):ℝ:=
  smoothBlock ab g (F.block (b-a) ω)

theorem smoothBrown_gaussian (F:FBM (1/2)){a b:ℝ}(ab:a≤b):IsGaussianProcess (smoothBrown F ab) F.μ where
  hasGaussianLaw J:=by
    let L:C(I,ℝ)→L[ℝ](J→ℝ):=ContinuousLinearMap.pi fun i=>smoothBlock ab i.val
    have E:(fun w=>J.restrict (fun g=>smoothBrown F ab g w))=L∘F.block (b-a):=rfl
    rw [E];exact (F.block_law _).map _
theorem smoothBrown_meas (F:FBM (1/2)){a b:ℝ}(ab:a≤b)(g:SmoothWeight):Measurable (smoothBrown F ab g):=
  (smoothBlock ab g).measurable.comp (F.block_measurable _)
theorem smoothBrown_physical (F:FBM (1/2)){a b:ℝ}(ab:a<b)(g:SmoothWeight)(z:F.Ω):
    smoothBrown F ab.le g z=endpointIntegral a b g.w g.d (fun y=>F.B (y-a) z):=by
  change endpointIntegral a b g.w g.d (readPath a b (F.block (b-a) z))=_
  apply endpoint_function_congr ab.le
  intro y hy
  exact F.block_rescale (sub_pos.mpr ab) (sub_nonneg.mpr hy.1) (sub_le_sub_right hy.2 a) z
#print axioms smoothBrown_gaussian
#print axioms smoothBrown_physical
end KiwiLean.R033