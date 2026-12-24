import KiwiLean.R033.CltInput
import Mathlib.Probability.Moments.Variance
/-! Exact L² price of a measurable, centered per-letter replacement on
the actual iid coefficient vector. No independence of the *paired*
coefficient and Gaussian vectors is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem normalized_iid_energy (ν:Measure ℝ) [IsProbabilityMeasure ν] {n:ℕ}(hn:0<n) (D:ℝ→ℝ)
    (md:Measurable D)(L:MemLp D 2 ν)(m0:(∫x,D x ∂ν)=0):
    (∫v : Fin n→ℝ,(groupStatistic n (fun j=>D (v j)))^2 ∂Measure.pi (fun _:Fin n=>ν))=∫x,D x^2 ∂ν:=by
  let V:=Measure.pi fun _:Fin n=>ν
  let X:=fun (j:Fin n) (v:Fin n→ℝ)=>D (v j)
  let S:=∑j:Fin n,X j
  have law(j:Fin n):HasLaw (fun v:Fin n→ℝ=>v j) ν V:=(measurePreserving_eval (fun _:Fin n=>ν) j).hasLaw
  have ind:iIndepFun X V:=iIndepFun_pi (μ:=fun _:Fin n=>ν) (X:=fun _=>D) (fun _=>md.aemeasurable)
  have l(j:Fin n):MemLp (X j) 2 V:=L.comp_measurePreserving (measurePreserving_eval (fun _:Fin n=>ν) j)
  have z(j:Fin n):V[X j]=0:=((law j).integral_comp md.aestronglyMeasurable).trans m0
  have v(j:Fin n):Var[X j;V]=∫x,D x^2 ∂ν:=by
    rw [variance_of_integral_eq_zero (l j).aemeasurable (z j)]
    exact (law j).integral_comp (f:=fun x=>D x^2) (md.pow_const 2).aestronglyMeasurable
  have sl:MemLp S 2 V:=memLp_finsetSum' _ (fun j _=>l j)
  have sz:V[S]=0:=by
    change (∫w,(∑j:Fin n,X j) w ∂V)=0
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun j _=>(l j).integrable (by norm_num))]
    simp only [z,sum_const_zero]
  have se:(∫w,S w^2 ∂V)=(n:ℝ)*(∫x,D x^2 ∂ν):=by
    rw [←variance_of_integral_eq_zero sl.aemeasurable sz]
    change Var[∑j:Fin n,X j;V]=_
    rw [IndepFun.variance_sum (fun j _=>l j) (fun _ _ _ _ hij=>ind.indepFun hij)]
    simp [v]
  have p:0<(n:ℝ):=by exact_mod_cast hn
  have E(w:Fin n→ℝ):groupStatistic n (fun j=>D (w j))=S w/√(n:ℝ):=by
    simp only [groupStatistic,S,Finset.sum_apply,X]
  simp_rw [E,div_pow,sq_sqrt p.le]
  rw [integral_div]
  change (∫w,S w^2 ∂V)/(n:ℝ)=_
  rw [se,mul_div_cancel_left₀ _ p.ne']

theorem raw_group_residual (ν:Measure ℝ) [IsProbabilityMeasure ν] {n:ℕ}(hn:0<n) (Z:ℝ→ℝ)
    (mz:Measurable Z) (X2:MemLp (fun x:ℝ=>x) 2 ν) (Z2:MemLp Z 2 ν)
    (mX:(∫x,x ∂ν)=0) (mZ:(∫x,Z x ∂ν)=0):
    (∫v : Fin n→ℝ,(groupStatistic n v-groupStatistic n (fun j=>Z (v j)))^2
       ∂Measure.pi (fun _:Fin n=>ν))=∫x,(x-Z x)^2 ∂ν:=by
  let D:=fun x:ℝ=>x-Z x
  have zm:(∫x,D x ∂ν)=0:=by
    change (∫x,x-Z x ∂ν)=0;rw [integral_sub (X2.integrable (by norm_num)) (Z2.integrable (by norm_num)),mX,mZ,sub_zero]
  have E(v:Fin n→ℝ):groupStatistic n (fun j=>D (v j))=groupStatistic n v-groupStatistic n (fun j=>Z (v j)):=by
    simp only [groupStatistic,D,Finset.sum_sub_distrib,sub_div]
  have Q:=normalized_iid_energy ν hn D (measurable_id.sub mz) (X2.sub Z2) zm
  simpa only [E,D] using Q
#print axioms raw_group_residual
end KiwiLean.R033
