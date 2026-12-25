import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! Read any continuously differentiable endpoint weight from a càdlàg
primitive, with the strict cumulative convention (an atom at the right
cutoff is omitted). The test includes constant kernels, unlike a change
of variable using the logarithm of the right frequency. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Finset MeasureTheory Real
def epStep (x u y:ℝ):ℝ:=if x<y then u else 0
def endpointIntegral (a b:ℝ) (f df V:ℝ→ℝ):ℝ:=
  f b*V b-∫y in a..b,df y*V y
theorem epStep_eq (x u:ℝ)(g:ℝ→ℝ):
    (fun y=>g y*epStep x u y)=(Ioi x).indicator (fun y=>g y*u):=by
  funext y
  by_cases h:x<y <;>simp [epStep,h,Set.mem_Ioi]
theorem epStep_integrable (a b x u:ℝ){g:ℝ→ℝ}(cg:Continuous g):
    IntervalIntegrable (fun y=>g y*epStep x u y) volume a b:=by
  rw [epStep_eq,intervalIntegrable_iff]
  exact IntegrableOn.indicator (((cg.mul continuous_const).intervalIntegrable a b).def') measurableSet_Ioi
theorem single_endpoint_integral {a b x:ℝ}(ab:a≤b)(ax:a≤x)(u:ℝ)
    {f df:ℝ→ℝ}(cd:Continuous df)(der:∀y,HasDerivAt f (df y) y):
    endpointIntegral a b f df (epStep x u)=(if x<b then f x*u else 0):=by
  classical
  by_cases h:x<b
  · have S:Ioi x∩Ioc a b=Ioc x b:=by
      ext y
      exact ⟨fun hy=>⟨hy.1,hy.2.2⟩,fun hy=>⟨hy.1,ax.trans_lt hy.1,hy.2⟩⟩
    have I:(∫y in a..b,df y*epStep x u y)=(f b-f x)*u:=by
      rw [epStep_eq,intervalIntegral.integral_of_le ab,MeasureTheory.integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,S,←intervalIntegral.integral_of_le h.le,
        intervalIntegral.integral_mul_const,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>der y) (cd.intervalIntegrable x b)]
    rw [endpointIntegral,I]
    simp only [epStep,h,ite_true];ring
  · have I:(∫y in a..b,df y*epStep x u y)=0:=by
      calc _ = ∫_ in a..b,(0:ℝ):=by
                 apply intervalIntegral.integral_congr
                 intro y hy
                 rw [uIcc_of_le ab] at hy
                 simp [epStep,not_lt.mpr (hy.2.trans (not_lt.mp h))]
           _ = 0:=by simp
    rw [endpointIntegral,I];simp [epStep,h]
theorem physical_endpoint_gap {ι:Type*}[Fintype ι] {a b M L B:ℝ}
    (ab:a≤b)(x u:ι→ℝ)(ax:∀i,a≤x i)(W:ℝ→ℝ)(cw:Continuous W)
    {f df:ℝ→ℝ}(cd:Continuous df)(der:∀y,HasDerivAt f (df y) y)
    (bound:∀y∈Icc a b,|(∑i,epStep (x i) (u i) y)-W y|≤M)
    (hf:|f b|≤B)(hd:∀y∈Icc a b,|df y|≤L):
    |(∑i,if x i<b then f (x i)*u i else 0)-endpointIntegral a b f df W|≤(B+L*(b-a))*M:=by
  let V:=fun y=>∑i,epStep (x i) (u i) y
  have iv:IntervalIntegrable (fun y=>df y*V y) volume a b:=by
    simp only [V,Finset.mul_sum]
    rw [show (fun y=>∑i,df y*epStep (x i) (u i) y)=(∑i,fun y=>df y*epStep (x i) (u i) y) by funext y;simp]
    exact IntervalIntegrable.sum Finset.univ (fun i _=>epStep_integrable a b (x i) (u i) cd)
  have iw:IntervalIntegrable (fun y=>df y*W y) volume a b:=(cd.mul cw).intervalIntegrable _ _
  have E:endpointIntegral a b f df V=(∑i,if x i<b then f (x i)*u i else 0):=by
    simp only [V,endpointIntegral,Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (fun i _=>epStep_integrable a b (x i) (u i) cd),←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _=>single_endpoint_integral ab (ax i) (u i) cd der
  rw [←E]
  have Lin:endpointIntegral a b f df V-endpointIntegral a b f df W=
      f b*(V b-W b)-(∫y in a..b,df y*(V y-W y)):=by
    simp only [endpointIntegral,mul_sub,intervalIntegral.integral_sub iv iw];ring
  rw [Lin]
  have Int:|∫y in a..b,df y*(V y-W y)|≤L*M*(b-a):=by
    rw [←abs_of_nonneg (sub_nonneg.mpr ab)]
    rw [←Real.norm_eq_abs (∫y in a..b,df y*(V y-W y))]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le ab] at hy
    have h:Icc a b y:=⟨hy.1.le,hy.2⟩
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hd y h) (bound y h) (abs_nonneg _) ((abs_nonneg _).trans (hd y h))
  have J:|f b*(V b-W b)|≤B*M:=by
    rw [abs_mul]
    exact mul_le_mul hf (bound b ⟨ab,le_rfl⟩) (abs_nonneg _) ((abs_nonneg _).trans hf)
  exact (abs_sub ..).trans ((add_le_add J Int).trans_eq (by ring))
#print axioms single_endpoint_integral
#print axioms physical_endpoint_gap
end KiwiLean.R033
