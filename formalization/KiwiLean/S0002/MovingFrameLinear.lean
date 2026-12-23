import KiwiLean.S0002.UnrestrictedVariation

/-! Exact first ambient linearization along the true co-moving circle.
Two integrations by parts remove **all** derivatives of the radial
displacement and all undifferentiated tangential displacements. -/
namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory
open scoped Interval
private def prodD (f g : ℝ→ℝ) (t : ℝ) := deriv f t*g t+f t*deriv g t

private lemma prodD_data {f g : ℝ→ℝ} (hf : AbsolutelyContinuousOnInterval f 0 period)
    (hg : AbsolutelyContinuousOnInterval g 0 period)
    (pf : f period=f 0) (pg : g period=g 0) :
    IntervalIntegrable (prodD f g) volume 0 period ∧ (∫ t in (0:ℝ)..period,prodD f g t)=0 := by
  refine ⟨(hf.intervalIntegrable_deriv.mul_continuousOn hg.continuousOn).add
    (hg.intervalIntegrable_deriv.continuousOn_mul hf.continuousOn),?_⟩
  unfold prodD
  rw [hf.integral_deriv_mul_eq_sub hg,pf,pg,sub_self]

/-- D=F−RF, R=(RF)′, S=RA, U=Df(e)e, V=Df(e′)e′.
This is the actual algebraic differential of f(u)−f(u′): no
differentiability of the curve's velocity is used in this lemma. -/
def linearTerm (U V D R A S a b c : ℝ→ℝ) (t : ℝ) :=
  a t*U t+b t*deriv D t+c t*A t+deriv a t*R t-(a t+deriv b t)*V t-deriv c t*S t

theorem projected_linear_identity (U V D R A S a b c : ℝ→ℝ)
    (hU : Continuous U) (hV : Continuous V) (hA : Continuous A)
    (hD : ContDiff ℝ 1 D) (hR : ContDiff ℝ 1 R) (hS : ContDiff ℝ 1 S)
    (ha : AbsolutelyContinuousOnInterval a 0 period) (hb : AbsolutelyContinuousOnInterval b 0 period)
    (hc : AbsolutelyContinuousOnInterval c 0 period)
    (pa : a period=a 0) (pb : b period=b 0) (pc : c period=c 0)
    (pD : D period=D 0) (pR : R period=R 0) (pS : S period=S 0) :
    (∫ t in (0:ℝ)..period,linearTerm U V D R A S a b c t)=
      (∫ t in (0:ℝ)..period,c t*(A t+deriv S t))+
      ∫ t in (0:ℝ)..period, a t*(U t-V t-deriv R t)-deriv b t*(V t+D t) := by
  let G (t : ℝ) := c t*(A t+deriv S t)
  let J (t : ℝ) := a t*(U t-V t-deriv R t)-deriv b t*(V t+D t)
  have gi : IntervalIntegrable G volume 0 period :=
    (hc.continuousOn.mul (hA.add (hS.continuous_deriv (by decide))).continuousOn).intervalIntegrable
  have ji : IntervalIntegrable J volume 0 period :=
    (ha.continuousOn.mul ((hU.sub hV).sub (hR.continuous_deriv (by decide))).continuousOn).intervalIntegrable.sub
      (hb.intervalIntegrable_deriv.mul_continuousOn (hV.add hD.continuous).continuousOn)
  obtain ⟨ia,za⟩ := prodD_data ha hR.contDiffOn.absolutelyContinuousOnInterval pa pR
  obtain ⟨ib,zb⟩ := prodD_data hb hD.contDiffOn.absolutelyContinuousOnInterval pb pD
  obtain ⟨ic,zc⟩ := prodD_data hc hS.contDiffOn.absolutelyContinuousOnInterval pc pS
  have h (t) : linearTerm U V D R A S a b c t=
      G t+J t+prodD a R t+prodD b D t-prodD c S t := by unfold linearTerm G J prodD;ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (((gi.add ji).add ia).add ib) ic,
    intervalIntegral.integral_add ((gi.add ji).add ia) ib,intervalIntegral.integral_add (gi.add ji) ia,
    intervalIntegral.integral_add gi ji,za,zb,zc,add_zero,sub_zero,add_zero]

/-- The displayed exact remainder is quadratic in the displacement and
its velocity plus the scalar round-speed excess. Neither a′, b, nor
a uniform velocity-closeness assumption occurs. -/
theorem projected_error_bound {a db K L B s W V : ℝ}
    (hw : 0≤W) (hv : 0≤V) (ha : 2*a= -W)
    (hb : 2*(a+db)=s^2-1-V) (hK : |K|≤B) (hL : |L|≤B) :
    |a*K-db*L|≤B*(W+(|s^2-1|+V)/2) := by
  have b0 := (abs_nonneg L).trans hL
  have a0 : |a|=W/2 := by rw [abs_of_nonpos (by linarith)];linarith
  have d0 : |db|≤(|s^2-1|+V+W)/2 := by
    apply abs_le.mpr
    constructor <;> linarith [neg_abs_le (s^2-1),le_abs_self (s^2-1)]
  have aB := mul_le_mul a0.le hK (abs_nonneg K) (by linarith : 0≤W/2)
  have bB := mul_le_mul d0 hL (abs_nonneg L) (by positivity)
  have H := abs_sub (a*K) (db*L)
  rw [abs_mul,abs_mul] at H
  nlinarith only [H,aB,bB]

#print axioms projected_linear_identity
#print axioms projected_error_bound
end
end KiwiLean.S0002.Spectral
