import KiwiLean.R033.MaximalL2
import KiwiLean.R033.LogTruncation
/-! Genuine unconditional normalized block primitive control at the exact
logarithmic moment. The reference is the centered truncation of the same
sample, not a Gaussian coupling assumed as data. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
def tailValue (A x:ℝ):ℝ:=if |x|≤A then 0 else x
theorem tailValue_meas (A:ℝ):Measurable (tailValue A):=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const measurable_id
theorem tailValue_le (A x:ℝ):|tailValue A x|≤|x|:=by
  unfold tailValue;split <;> simp
theorem tailValue_clip {Ω:Type*} (a:Ω→ℝ) (A:ℝ) (ω:Ω):tailValue A (a ω)=a ω-clipped a A ω:=by
  unfold tailValue clipped;split <;> simp
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
def tailDiff (a:ℕ→Ω→ℝ) (μ:Measure Ω) (A:ℝ) (i:ℕ) (ω:Ω):ℝ:=
  tailValue A (a i ω)-(∫v,tailValue A (a i v) ∂μ)
theorem finite_block_truncation (ind:iIndepFun a μ) (ma:∀j,Measurable (a j)) (H:∀j,MemLp (a j) 2 μ)
    {γ t C:ℝ} (hg:0≤γ) (ht:0<t) (mom:∀j,Integrable (momentLoad (a j) γ) μ)
    (bound:∀j,(∫ω,momentLoad (a j) γ ω ∂μ)≤C) (n:ℕ):
    (∫ω,(runAbs (fun j=>tailDiff a μ (exp t) j ω) n)^2 ∂μ)≤4*(n:ℝ)*C/t^γ:=by
  let A:=exp t
  let T:=fun j ω=>tailValue A (a j ω)
  let Y:=tailDiff a μ A
  have mt (j:ℕ):Measurable (T j):=(tailValue_meas A).comp (ma j)
  have st (j:ℕ):MemLp (T j) 2 μ:=(H j).norm.mono' (mt j).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω=>tailValue_le _ _))
  have my (j:ℕ):Measurable (Y j):=(mt j).sub measurable_const
  have sy (j:ℕ):MemLp (Y j) 2 μ:=(st j).sub (memLp_const (μ[T j]))
  have zy (j:ℕ):μ[Y j]=0:=by
    change (∫ω,T j ω-μ[T j] ∂μ)=0
    rw [integral_sub ((st j).integrable (by norm_num)) (integrable_const _)]
    simp
  let f:=fun (j:ℕ) (x:ℝ)=>tailValue A x-(∫v,T j v ∂μ)
  have iy:iIndepFun Y μ:=by
    change iIndepFun (fun i=>f i ∘ a i) μ
    exact ind.comp f (fun i=>(tailValue_meas A).sub measurable_const)
  have var (j:ℕ):Var[Y j;μ]≤C/t^γ:=by
    change variance (fun ω=>T j ω-μ[T j]) μ≤_
    rw [variance_sub_const (mt j).aestronglyMeasurable]
    calc variance (T j) μ≤∫ω,(T j ω)^2 ∂μ:=variance_le_expectation_sq (mt j).aestronglyMeasurable
         _=∫ω,(a j ω-clipped (a j) (exp t) ω)^2 ∂μ:=by simp only [T,A,tailValue_clip]
         _≤(∫ω,momentLoad (a j) γ ω ∂μ)/t^γ:=log_tail_energy _ hg ht (mom j)
         _≤_:=div_le_div_of_nonneg_right (bound j) (Real.rpow_nonneg ht.le γ)
  have M:=independent_maximal_L2 iy my sy zy n
  have V:=sum_le_sum (s:=range n) (f:=fun i=>Var[Y i;μ]) (g:=fun _=>C/t^γ) (fun i _=>var i)
  have E:(∑ _i∈range n,C/t^γ)=(n:ℝ)*(C/t^γ):=by simp
  rw [E] at V
  change _≤4*(n:ℝ)*C/t^γ
  exact M.trans ((mul_le_mul_of_nonneg_left V (by norm_num : (0:ℝ)≤4)).trans_eq (by ring))
#print axioms finite_block_truncation
end KiwiLean.R033
