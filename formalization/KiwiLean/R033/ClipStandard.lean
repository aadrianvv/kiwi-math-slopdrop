import KiwiLean.R033.ClipVariance
/-! Restoring variance on the same sampling space costs only a constant
multiple of the removed L² energy. This gives a measurable standardized,
bounded innovation for every non-Gaussian Kac block. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal ProbabilityTheory
theorem standardized_clip (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν) (H0:(∫x,x ∂ν)=0) (H2:(∫x,x^2 ∂ν)=1)
    {A:ℝ} (a0:0≤A) (small:(∫x,tailValue A x^2 ∂ν)≤3/8):
    ∃Z:ℝ→ℝ, Measurable Z ∧ (∀x,|Z x|≤4*A) ∧ (∫x,Z x ∂ν)=0 ∧ (∫x,Z x^2 ∂ν)=1 ∧
      (∫x,(x-Z x)^2 ∂ν)≤6*(∫x,tailValue A x^2 ∂ν):=by
  let B:=clipValue A
  let T:=tailValue A
  let σ:=√(Var[B;ν])
  let m:=∫x,B x ∂ν
  let Z:=fun x:ℝ=>(B x-m)/σ
  let τ:=∫x,T x^2 ∂ν
  obtain ⟨neg,_,low,up⟩:=clip_variance_control (μ:=ν) (fun x:ℝ=>x) H H0 H2 A
  change ν[T]= -m at neg
  change 1-2*τ≤Var[B;ν] at low
  change Var[B;ν]≤1 at up
  have sq:σ^2=Var[B;ν]:=Real.sq_sqrt (variance_nonneg _ _)
  have lh:1/2≤σ:=Real.le_sqrt_of_sq_le (by change τ≤3/8 at small;linarith only [small,low])
  have sh:σ≤1:=Real.sqrt_le_one.mpr up
  have sp:0<σ:=by linarith only [lh]
  have iB:MemLp B 2 ν:=H.norm.mono' (clipValue_meas A).aestronglyMeasurable (ae_of_all _ (fun x=>clipValue_le A x))
  have iT:MemLp T 2 ν:=H.norm.mono' (tailValue_meas A).aestronglyMeasurable (ae_of_all _ (fun x=>tailValue_le A x))
  have im:=iB.integrable (by norm_num)
  have mb:|m|≤A:=(abs_integral_le_integral_abs.trans ((integral_mono im.abs (integrable_const A)
    (fun x=>clipValue_cap a0 x)).trans_eq (by simp)))
  have meas:Measurable Z:=((clipValue_meas A).sub measurable_const).div_const _
  have bound(x:ℝ):|Z x|≤4*A:=by
    rw [show |Z x|=|B x-m|/σ by simp [Z,abs_div,abs_of_pos sp]]
    apply (div_le_iff₀ sp).mpr
    have tri:|B x-m|≤|B x|+|m|:=by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (B x) 0 m
    have d:|B x-m|≤2*A:=tri.trans (by linarith only [clipValue_cap a0 x,mb])
    nlinarith only [d,mul_le_mul_of_nonneg_right lh a0]
  have mean:(∫x,Z x ∂ν)=0:=by
    dsimp only [Z]
    rw [integral_div,integral_sub im (integrable_const _)]
    simp [m]
  have second:(∫x,Z x^2 ∂ν)=1:=by
    dsimp only [Z]
    simp_rw [div_pow]
    rw [integral_div,←variance_eq_integral (clipValue_meas A).aemeasurable,←sq,div_self (sq_pos_of_pos sp).ne']
  refine ⟨Z,meas,bound,mean,second,?_⟩
  let E:=fun x:ℝ=>T x-ν[T]
  have be(x:ℝ): (x-Z x)^2≤2*(E x)^2+2*(σ-1)^2*(Z x)^2:=by
    have h:σ*Z x=B x-m:=by dsimp only [Z];field_simp
    have bt:B x+T x=x:=(clip_partition A x).1
    have whole:x-Z x=E x+(σ-1)*Z x:=by dsimp only [E];rw [neg];nlinarith only [h,bt]
    rw [whole];nlinarith only [sq_nonneg (E x-(σ-1)*Z x)]
  have iE:Integrable (fun x=>(E x)^2) ν:=(iT.sub (memLp_const (ν[T]))).integrable_sq
  have iZ2:MemLp Z 2 ν:=MemLp.of_bound meas.aestronglyMeasurable (4*A) (ae_of_all _ (fun x=>bound x))
  have iZ:Integrable (fun x=>Z x^2) ν:=iZ2.integrable_sq
  have U:=integral_mono_of_nonneg (μ:=ν) (f:=fun x=>(x-Z x)^2) (ae_of_all _ (fun _=>sq_nonneg _))
    ((iE.const_mul 2).add (iZ.const_mul (2*(σ-1)^2))) (ae_of_all _ be)
  have Tvar:(∫x,E x^2 ∂ν)=Var[T;ν]:=(variance_eq_integral (tailValue_meas A).aemeasurable).symm
  have Tle:Var[T;ν]≤τ:=variance_le_expectation_sq (tailValue_meas A).aestronglyMeasurable
  change (∫x,(x-Z x)^2 ∂ν)≤∫x,(2*E x^2+2*(σ-1)^2*Z x^2) ∂ν at U
  rw [integral_add (iE.const_mul 2) (iZ.const_mul _),integral_const_mul,integral_const_mul,Tvar,second,mul_one] at U
  have bo: (σ-1)^2≤1-σ^2:=by nlinarith only [mul_nonneg sp.le (sub_nonneg.mpr sh)]
  change (∫x,(x-Z x)^2 ∂ν)≤6*τ
  linarith only [U,Tle,low,sq,bo]
#print axioms standardized_clip
end KiwiLean.R033
