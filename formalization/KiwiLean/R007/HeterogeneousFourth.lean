import KiwiLean.R033.FourthSum
import KiwiLean.R007.PhysicalLetterLaw
/-! An actual (possibly heterogeneous) finite independent centered row.
Its fourth moment is bounded at the sum-of-variances scale, not by an
iid estimate or by the triangle inequality over the cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Moments
open MeasureTheory ProbabilityTheory Finset KiwiLean.R033
open scoped ENNReal ProbabilityTheory

theorem finite_fourth_bound {ι Ω:Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ι→Ω→ℝ}
    (ind:iIndepFun a μ) (ma:∀j,Measurable (a j)) (lp:∀j,MemLp (a j) 4 μ)
    (center:∀i,μ[a i]=0) (s:Finset ι):
    (∫w,(∑j∈s,a j w)^4 ∂μ)≤(∑j∈s,∫w,a j w^4 ∂μ)+3*(∑j∈s,∫w,a j w^2 ∂μ)^2 := by
  let S(t:Finset ι):Ω→ℝ:=∑i∈t,a i
  have sEval(t:Finset ι) (w:Ω):S t w=∑j∈t,a j w:=by simp only [S,Finset.sum_apply]
  have sm(t:Finset ι):Measurable (S t):=by
    rw [show S t=(fun w=>∑j∈t,a j w) from funext (sEval t)]
    exact Finset.measurable_sum _ fun j _=>ma j
  have sl(t:Finset ι):MemLp (S t) 4 μ:=memLp_finsetSum' _ fun j _=>lp j
  have zs(t:Finset ι):μ[S t]=0:=by
    simp only [sEval]
    rw [integral_finsetSum _ (fun j _=>(lp j).integrable (by norm_num))]
    simp only [center,sum_const_zero]
  have sq(t:Finset ι):(∫w,S t w^2 ∂μ)=∑j∈t,∫w,a j w^2 ∂μ := by
    rw [←variance_of_integral_eq_zero (sm t).aemeasurable (zs t)]
    change Var[∑j∈t,a j;μ]=_
    rw [IndepFun.variance_sum (fun j _=>(lp j).mono_exponent (by norm_num)) (fun _ _ _ _ hij=>ind.indepFun hij)]
    exact sum_congr rfl fun j _=>variance_of_integral_eq_zero (ma j).aemeasurable (center j)
  simp_rw [←sEval s]
  induction s using Finset.induction_on with
  | empty=>simp [S]
  | @insert j t h ih=>
    have hplus (w:Ω):S (insert j t) w=S t w+a j w:=by simp [S,sum_insert h,add_comm]
    have K:=independent_fourth_add (ind.indepFun_finsetSum_of_notMem ma h)
      (sm t) (ma j) (sl t) (lp j) (zs t) (center j)
    simp_rw [hplus]
    rw [K,sq]
    simp only [sum_insert h]
    nlinarith only [ih,sq_nonneg (∫w,a j w^2 ∂μ)]

#print axioms finite_fourth_bound
end KiwiLean.R007.Moments
