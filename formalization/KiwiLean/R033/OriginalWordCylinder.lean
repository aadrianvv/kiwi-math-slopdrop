import KiwiLean.R033.WordCylinder
import KiwiLean.R033.OriginalLacunary
/-! Remove the support-point inputs and use the actual iid sampling
space for the positivity cylinders. Every nonconstant integrable law of
nonnegative mean admits the same two-sign construction. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

theorem support_straddles_mean (ν:Measure ℝ) [IsProbabilityMeasure ν] (I:Integrable (fun x:ℝ=>x) ν)
    (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c)):
    ∃a c:ℝ,a∈ν.support ∧ c∈ν.support ∧ c<(∫x,x ∂ν) ∧ (∫x,x ∂ν)<a:=by
  let m:=∫x,x ∂ν
  have above:∃a∈ν.support,m<a:=by
    by_contra! h
    have H:0≤ᵐ[ν] (fun x:ℝ=>m-x):=by
      filter_upwards [Measure.support_mem_ae (μ:=ν)] with x hx;exact sub_nonneg.mpr (h x hx)
    have E:(∫x,m-x ∂ν)=0:=by rw [integral_sub (integrable_const _) I,integral_const];simp [m]
    have ae:=(integral_eq_zero_iff_of_nonneg_ae H ((integrable_const m).sub I)).mp E
    apply nc m
    filter_upwards [ae] with x hx;change m-x=0 at hx;linarith
  have below:∃c∈ν.support,c<m:=by
    by_contra! h
    have H:0≤ᵐ[ν] (fun x:ℝ=>x-m):=by
      filter_upwards [Measure.support_mem_ae (μ:=ν)] with x hx;exact sub_nonneg.mpr (h x hx)
    have E:(∫x,x-m ∂ν)=0:=by rw [integral_sub I (integrable_const _),integral_const];simp [m]
    have ae:=(integral_eq_zero_iff_of_nonneg_ae H (I.sub (integrable_const m))).mp E
    apply nc m
    filter_upwards [ae] with x hx;change x-m=0 at hx;linarith
  obtain ⟨a,ma,up⟩:=above
  obtain ⟨c,mc,lo⟩:=below
  exact ⟨a,c,ma,mc,lo,up⟩

theorem original_prefix_cylinder {Ω:Type} [MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (I:Integrable (fun x:ℝ=>x) ν) (avg:0≤∫x,x ∂ν)
    (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c))
    (X:ℕ→Ω→ℝ) (ind:iIndepFun X μ)(iid:∀i,HasLaw (X i) ν μ):
    ∃δ κ:ℝ,0<δ ∧ 0<κ ∧ ∃N:ℕ,∀n,N≤n→
    0<μ.real {w|∀x:ℝ,|x|≤1+δ → κ*evenMass n x≤(kac (2*n) (fun i=>X i w)).eval x}:=by
  obtain ⟨a,c,sa,sc,lo,up⟩:=support_straddles_mean ν I nc
  obtain ⟨δ,κ,hδ,hκ,N,H⟩:=positive_iid_prefix_cylinder ν (avg.trans_lt up) (lo.trans up) sa sc
  refine ⟨δ,κ,hδ,hκ,N,?_⟩
  intro n hn
  let f:=fun w (i:Fin (2*n))=>X i w
  have law:HasLaw f (Measure.pi (fun _:Fin (2*n)=>ν)) μ:=
    (ind.precomp (g:=fun j:Fin (2*n)=>j.val) Fin.val_injective).hasLaw_pi (fun i=>iid i.val)
  let A:= {v:Fin (2*n)→ℝ|∀x:ℝ,|x|≤1+δ→κ*evenMass n x≤finiteKac (2*n) v x}
  have closed:IsClosed A:=by
    let J:={x:ℝ//|x|≤1+δ}
    have eq:A=⋂x:J,{v:Fin (2*n)→ℝ|κ*evenMass n x.val≤finiteKac (2*n) v x.val}:=by
      ext v;simp [A,J]
    rw [eq]
    exact isClosed_iInter (fun x=>isClosed_le continuous_const (by unfold finiteKac;fun_prop))
  have e(w x):finiteKac (2*n) (f w) x=(kac (2*n) (fun i=>X i w)).eval x:=by
    unfold finiteKac;rw [kac_eval,Fin.sum_univ_eq_sum_range (fun j=>X j w*x^j) (2*n)]
  have prob:=law.measureReal_eq (p:=fun v=>v∈A) closed.measurableSet
  have pre:f ⁻¹' A={w|∀x:ℝ,|x|≤1+δ → κ*evenMass n x≤(kac (2*n) (fun i=>X i w)).eval x}:=by
    ext w;simp only [Set.mem_preimage,Set.mem_ofPred_eq,A,e]
  change μ.real (f ⁻¹' A)=_ at prob
  rw [←pre,prob];exact H n hn
#print axioms support_straddles_mean
#print axioms original_prefix_cylinder
end KiwiLean.R033
