import KiwiLean.R007.ExactLatePinnedSupport
import KiwiLean.R007.ExactPhysicalRegressionGram
/-! Match the scalar Fourier slice to the literal two-charge
orthogonal projection in the original four independent Gaussian wings.
Coordinate order is row λ, row γ, column λ, column γ. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal RealInnerProductSpace Interval

def pairLoad {a b:ℝ}(p:Bool)(f g:Wing a b):FourWing a b:=
  if p then WithLp.toLp 2 ![0,f,0,g] else WithLp.toLp 2 ![f,0,g,0]

theorem pairLoad_geometry {a b:ℝ}(s:Bool)(f g u:Wing a b):
    ‖pairLoad s f g‖^2=⟪f,f⟫+⟪g,g⟫ ∧
    ⟪pairLoad s f g,wingPin u s⟫=⟪f,u⟫+⟪g,u⟫ ∧
    ⟪pairLoad s f g,wingPin u (!s)⟫=0 ∧ ‖wingPin u s‖^2=2*⟪u,u⟫:=by
  cases s <;> simp only [←real_inner_self_eq_norm_sq,PiLp.inner_apply] <;>
    simp [pairLoad,wingPin,Fin.sum_univ_succ,two_mul]

theorem integrated_wing_grams {a b:ℝ}(ap:0<a)(ab:a≤b)(f g:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g):
    let U:=wing ap ab id continuous_id;let F:=wing ap ab f fc;let G:=wing ap ab g gc
    2*⟪U,U⟫=areaCoeff a b ∧ ⟪F,U⟫+⟪G,U⟫=crossCoeff a b f g ∧
       ⟪F,F⟫+⟪G,G⟫=markCoeff a b f g:=by
  intro U F G
  have H:ContinuousOn wingDensity (Icc a b):=by
    apply (clip_density_continuous ap).continuousOn.congr;intro x hx
    dsimp[lowerClipDensity];rw[max_eq_right hx.1]
  have hInt (f g:ℝ→ℝ)(p:Continuous f)(q:Continuous g):
      IntervalIntegrable (fun y=>f y*g y*wingDensity y) volume a b:=
    (((p.mul q).continuousOn).mul H).intervalIntegrable_of_Icc ab
  dsimp only[U,F,G];simp only[wing_inner ap ab]
  refine ⟨?_,?_,?_⟩
  · rw[areaCoeff];congr 1;apply intervalIntegral.integral_congr;intro x hx;dsimp;ring
  · rw [←intervalIntegral.integral_add (hInt f id fc continuous_id) (hInt g id gc continuous_id)]
    apply intervalIntegral.integral_congr;intro x hx;dsimp[crossCoeff];ring
  · rw [←intervalIntegral.integral_add (hInt f f fc fc) (hInt g g gc gc)]
    apply intervalIntegral.integral_congr;intro x hx;dsimp[markCoeff];ring

theorem residual_norm_identity {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (x u:E):‖Macro.residual x u‖^2=‖x‖^2-⟪x,u⟫^2/‖u‖^2:=by
  by_cases h:u=0
  · simp [h,Macro.residual,Macro.coefficient]
  have nz:‖u‖^2≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  rw [←real_inner_self_eq_norm_sq (Macro.residual x u),Macro.residual,inner_sub_left,inner_sub_right,
      real_inner_smul_right,real_inner_smul_left,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm u x]
  unfold Macro.coefficient
  field_simp
  rw [real_inner_comm u x]
  ring

theorem residual_zero_response {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    {x u:E}(zero:⟪x,u⟫=0):Macro.residual x u=x:=by simp [Macro.residual,Macro.coefficient,zero]

theorem pairLoad_pinned_moments {a b:ℝ}(ap:0<a)(ab:a<b)(s:Bool)(f g:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g)(t:Bool→ℝ):
    let V:=pairLoad s (wing ap ab.le f fc) (wing ap ab.le g gc)
    let pins:=truePin ap ab.le
    ‖removeCharges pins V‖^2=markCoeff a b f g-(crossCoeff a b f g)^2/areaCoeff a b ∧
    pinShift pins t V=crossCoeff a b f g/areaCoeff a b*t s:=by
  intro V pins
  obtain ⟨nz,cov,other,sd⟩:=pairLoad_geometry s (wing ap ab.le f fc) (wing ap ab.le g gc) (wing ap ab.le id continuous_id)
  obtain ⟨aa,bb,cc⟩:=integrated_wing_grams ap ab.le f g fc gc
  have cov':⟪V,pins s⟫=crossCoeff a b f g:=cov.trans bb
  have sd':‖pins s‖^2=areaCoeff a b:=sd.trans aa
  have nz':‖V‖^2=markCoeff a b f g:=nz.trans cc
  have oth:⟪V,pins (!s)⟫=0:=other
  have pr:removeCharges pins V=Macro.residual V (pins s):=by
    unfold removeCharges;cases s
    · change ⟪V,pins true⟫=0 at oth
      apply residual_zero_response
      rw [Macro.residual,inner_sub_left,real_inner_smul_left,truePins_orthogonal ap ab.le,oth];ring
    · change ⟪V,pins false⟫=0 at oth
      rw [residual_zero_response oth]
  refine ⟨by rw[pr,residual_norm_identity,cov',sd',nz'],?_⟩
  unfold pinShift Macro.coefficient
  cases s
  · change ⟪V,pins true⟫=0 at oth
    rw [cov',sd',oth];ring
  · change ⟪V,pins false⟫=0 at oth
    rw [cov',sd',oth];ring

#print axioms pairLoad_pinned_moments
end KiwiLean.R007.BlockFourier.MacroBridge
