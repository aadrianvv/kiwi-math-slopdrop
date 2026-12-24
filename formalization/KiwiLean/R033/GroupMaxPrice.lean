import KiwiLean.R033.GroupStitch
import KiwiLean.R033.MaximalL2
/-! Genuine L² every-prefix coupling from independent group endpoint
errors and the marginal fourth moments of within-group maximal paths.
The comparison never declares the two sides of the coupling independent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

theorem root_integral_bound {z:Ω→ℝ} (mz:Measurable z) (iz:Integrable z μ) (pos:∀w,0≤z w):
    Integrable (fun w=>sqrt (z w)) μ ∧ (∫w,sqrt (z w) ∂μ)≤sqrt (∫w,z w ∂μ):=by
  let f:=fun w=>sqrt (z w)
  have e:(fun w=>f w^2)=z:=funext fun w=>Real.sq_sqrt (pos w)
  have mf:Measurable f:=continuous_sqrt.measurable.comp mz
  have H:MemLp f 2 μ:=by
    apply (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).2
    rwa [e]
  refine ⟨H.integrable (by norm_num),Real.le_sqrt_of_sq_le ?_⟩
  have P:=variance_nonneg f μ
  rw [variance_eq_sub H] at P
  change 0≤(∫w,f w^2 ∂μ)-(∫w,f w ∂μ)^2 at P
  have eq:(∫w,f w^2 ∂μ)=∫w,z w ∂μ:=congrArg (fun t:Ω→ℝ=>∫w,t w ∂μ) e
  change (∫w,f w ∂μ)^2≤∫w,z w ∂μ
  linarith only [P,eq]

theorem within_fourth_integral (u:ℕ→Ω→ℝ) (mu:∀i,Measurable (u i)) (l m:ℕ)
    (H:∀g,Integrable (fun w=>(runAbs (groupPart (fun j=>u j w) l g) l)^4) μ):
    Integrable (fun w=>sqrt (withinFourth (fun j=>u j w) l m)) μ ∧
    (∫w,sqrt (withinFourth (fun j=>u j w) l m) ∂μ)≤
      √(∑g∈range (m+1),∫w,(runAbs (groupPart (fun j=>u j w) l g) l)^4 ∂μ):=by
  let z:=fun w=>withinFourth (fun j=>u j w) l m
  have mf(g:ℕ):Measurable (fun w=>runAbs (groupPart (fun j=>u j w) l g) l):=
    (runAbs_meas l).comp (Measurable.of_eval (fun j=>mu _))
  have Z:=root_integral_bound (z:=z)
    (Finset.measurable_fun_sum _ (fun g _=>(mf g).pow_const 4))
    (integrable_finsetSum _ (fun g _=>H g)) (fun w=>Finset.sum_nonneg (fun _ _=>by positivity))
  rw [show (∫w,z w ∂μ)=_ from integral_finsetSum _ (fun g _=>H g)] at Z
  exact Z

theorem stitched_L2 (u v:ℕ→Ω→ℝ) (mu:∀i,Measurable (u i)) (mv:∀i,Measurable (v i))
    (u2:∀i,MemLp (u i) 2 μ) (v2:∀i,MemLp (v i) 2 μ) {l:ℕ} (hl:0<l) (m:ℕ)
    (Z:ℕ→Ω→ℝ) (Ze:∀ i w,Z i w=groupDiff (fun j=>u j w) (fun j=>v j w) l i)
    (ind:iIndepFun Z μ) (mz:∀i,Measurable (Z i)) (z2:∀i,MemLp (Z i) 2 μ) (center:∀i,μ[Z i]=0)
    (UI:∀g,Integrable (fun w=>(runAbs (groupPart (fun j=>u j w) l g) l)^4) μ)
    (VI:∀g,Integrable (fun w=>(runAbs (groupPart (fun j=>v j w) l g) l)^4) μ):
    (∫w,(runAbs (fun j=>u j w-v j w) (m*l))^2 ∂μ) ≤
      3*(4*∑i∈range m,Var[Z i;μ]+
        √(∑g∈range (m+1),∫w,(runAbs (groupPart (fun j=>u j w) l g) l)^4 ∂μ)+
        √(∑g∈range (m+1),∫w,(runAbs (groupPart (fun j=>v j w) l g) l)^4 ∂μ)):=by
  let A:=fun w=>(runAbs (fun j=>Z j w) m)^2
  let B:=fun w=>sqrt (withinFourth (fun j=>u j w) l m)
  let C:=fun w=>sqrt (withinFourth (fun j=>v j w) l m)
  have ai:Integrable A μ:=(runAbs_memLp mz z2 m).integrable_sq
  obtain ⟨bi,bb⟩:=within_fourth_integral u mu l m UI
  obtain ⟨ci,cc⟩:=within_fourth_integral v mv l m VI
  have hi:Integrable (fun w=>(runAbs (fun j=>u j w-v j w) (m*l))^2) μ:=
    (runAbs_memLp (fun i=>(mu i).sub (mv i)) (fun i=>(u2 i).sub (v2 i)) (m*l)).integrable_sq
  have H:=integral_mono hi (((ai.add bi).add ci).const_mul 3) (fun w=>by
    have e:(fun j=>Z j w)=groupDiff (fun j=>u j w) (fun j=>v j w) l:=funext fun j=>Ze j w
    change _≤3*((runAbs (fun j=>Z j w) m)^2+B w+C w)
    rw [e];exact stitched_path _ _ hl m)
  change _≤∫w,3*(A w+B w+C w) ∂μ at H
  have iAB:Integrable (fun w=>A w+B w) μ:=ai.add bi
  have iC:Integrable C μ:=ci
  have iB:Integrable B μ:=bi
  have ABC:(∫w,A w+B w+C w ∂μ)=(∫w,A w+B w ∂μ)+∫w,C w ∂μ:=integral_add iAB iC
  have AB:(∫w,A w+B w ∂μ)=(∫w,A w ∂μ)+∫w,B w ∂μ:=integral_add ai iB
  rw [integral_const_mul,ABC,AB] at H
  have a:(∫w,A w ∂μ)≤_:=independent_maximal_L2 ind mz z2 center m
  exact H.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add a bb) cc) (by norm_num))
#print axioms stitched_L2
end KiwiLean.R033
